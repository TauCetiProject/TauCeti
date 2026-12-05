/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic

/-!
# Existence of joint eigenvectors for commuting endomorphisms

Every commuting family of triangularizable endomorphisms of a nonzero finite-dimensional vector
space has a joint eigenvector.  The proof is by induction on the dimension: either every
endomorphism is scalar, or the eigenspace of a nonscalar member is a nonzero proper subspace
preserved by the whole family.  Over an algebraically closed field, the triangularizability
hypothesis is automatic.

For a group representation with commuting, triangularizable image, such a joint eigenvector
exists.  The general `MonoidHom.unitHomOfJointEigenvector` construction from
`JointEigenvector/Basic.lean` packages its eigenvalue function as a unit-valued character.  Thus
every such representation has a one-dimensional submodule on which the group acts through that
character.  Over an algebraically closed field, triangularizability is automatic.  This is the
abelian base step for the fixed-line induction in the Lie--Kolchin theorem.

## Main declarations

* `TauCeti.exists_jointEigenvector_of_pairwise_commute`: a commuting triangularizable family has
  a joint eigenvector.
* `TauCeti.exists_iInf_eigenspace_ne_bot_of_pairwise_commute`: the same result in the joint
  eigenspace API.
* `TauCeti.exists_fixed_submodule_finrank_eq_one_of_exists_common_fixed_vector`: a common nonzero
  fixed vector spans a pointwise-fixed line.
* `TauCeti.exists_unitHom_jointEigenvector_of_pairwise_commute`: a group representation with
  commuting, triangularizable image has a joint eigenvector whose eigenvalues form a unit-valued
  character.
* `TauCeti.exists_unitHom_submodule_finrank_eq_one_of_pairwise_commute`: the resulting
  one-dimensional submodule, together with the character through which the group acts on it.

* `MonoidHom.exists_jointEigenvector_mem_of_apply_eq_smul`: a commuting monoid homomorphism
  preserving a finite-dimensional submodule extends prescribed eigenvalues on a nonzero vector to
  a joint eigenvector and monoid character.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.
* T. A. Springer, *Linear Algebraic Groups*, Lemma 2.4.2(i): over an algebraically closed field,
  a set of pairwise commuting matrices is simultaneously conjugate into the upper-triangular
  matrices, by the induction on an eigenspace of a non-scalar member that is used here.  The
  results below take triangularizability as a hypothesis instead, so that they also apply over a
  field that is not algebraically closed.

## Provenance

* `MonoidHom.exists_jointEigenvector_mem_of_apply_eq_smul` is adapted from `grh-lean`
  (https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic, PBC), file `src/Lib/LocalGL/Iwahori/SortedExponents.lean`
  (`New.exists_sorted_isIwahoriEigen_of_diagGL_smul`), extracting the linear-algebra core over an
  arbitrary algebraically closed field `K` and finite-dimensional invariant submodule `S`.
-/

public section

namespace TauCeti

open Set

universe u v w

noncomputable section

variable {K : Type u} {V : Type v} {ι : Type w}

/-- A nonzero vector fixed by a family of endomorphisms spans a one-dimensional submodule fixed
pointwise by that family. -/
theorem exists_fixed_submodule_finrank_eq_one_of_exists_common_fixed_vector
    [DivisionRing K] [AddCommGroup V] [Module K V]
    (f : ι → Module.End K V) (h : ∃ v : V, v ≠ 0 ∧ ∀ i, f i v = v) :
    ∃ p : Submodule K V, Module.finrank K p = 1 ∧ ∀ i, ∀ x ∈ p, f i x = x := by
  obtain ⟨v, hv, hfixed⟩ := h
  refine ⟨K ∙ v, finrank_span_singleton hv, fun i x hx ↦ ?_⟩
  rw [Submodule.mem_span_singleton] at hx
  obtain ⟨a, rfl⟩ := hx
  simp [hfixed]

variable [Field K] [AddCommGroup V] [Module K V]

/-- A pairwise-commuting family of triangularizable endomorphisms of a nonzero finite-dimensional
vector space has a joint eigenvector. -/
theorem exists_jointEigenvector_of_pairwise_commute [FiniteDimensional K V] [Nontrivial V]
    (f : ι → Module.End K V) (hcomm : Pairwise fun i j ↦ Commute (f i) (f j))
    (htri : ∀ i, ⨆ μ, (f i).maxGenEigenspace μ = ⊤) :
    ∃ (χ : ι → K) (v : V), v ≠ 0 ∧ ∀ i, v ∈ (f i).eigenspace (χ i) := by
  generalize hdim : Module.finrank K V = n
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
      classical
      by_cases hscalar : ∀ i, ∃ μ : K, f i = μ • (1 : Module.End K V)
      · choose χ hχ using hscalar
        obtain ⟨v, hv⟩ := exists_ne (0 : V)
        refine ⟨χ, v, hv, fun i ↦ Module.End.mem_eigenspace_iff.mpr ?_⟩
        rw [hχ i]
        simp
      · push Not at hscalar
        obtain ⟨i, hi⟩ := hscalar
        obtain ⟨μ, hμ⟩ := Module.End.exists_hasEigenvalue_of_genEigenspace_eq_top ⊤ (htri i)
        let p : Submodule K V := (f i).eigenspace μ
        have hp_ne_bot : p ≠ ⊥ := hμ
        have hp_ne_top : p ≠ ⊤ := by
          intro hp
          apply hi μ
          ext x
          have hx : x ∈ p := by rw [hp]; exact Submodule.mem_top
          simpa using Module.End.mem_eigenspace_iff.mp hx
        have hp (j : ι) : MapsTo (f j) p p := by
          apply (f i).mapsTo_genEigenspace_of_comm (g := f j) _ μ 1
          rcases eq_or_ne i j with rfl | hij
          · exact Commute.refl _
          · exact hcomm hij
        let f' : ι → Module.End K p := fun j ↦ (f j).restrict (hp j)
        have hcomm' : Pairwise fun j l ↦ Commute (f' j) (f' l) := by
          intro j l hjl
          exact LinearMap.restrict_commute (hcomm hjl) (hp j) (hp l)
        have htri' (j : ι) : ⨆ μ, (f' j).maxGenEigenspace μ = ⊤ :=
          Module.End.genEigenspace_restrict_eq_top (hp j) (htri j)
        have hp_finrank : Module.finrank K p < n := by
          rw [← hdim]
          exact Submodule.finrank_lt hp_ne_top
        let _ : Nontrivial p := Submodule.nontrivial_iff_ne_bot.mpr hp_ne_bot
        obtain ⟨χ, v, hv, hv_mem⟩ :=
          ih (Module.finrank K p) hp_finrank f' hcomm' htri' rfl
        refine ⟨χ, v, Submodule.coe_eq_zero.not.mpr hv, fun j ↦ ?_⟩
        apply (f j).eigenspace_restrict_le_eigenspace (hp j) (χ j)
        exact ⟨v, by simpa [f'] using hv_mem j, rfl⟩

/-- Over an algebraically closed field, every pairwise-commuting family of endomorphisms of a
nonzero finite-dimensional vector space has a joint eigenvector. -/
theorem exists_jointEigenvector_of_pairwise_commute_of_isAlgClosed [IsAlgClosed K]
    [FiniteDimensional K V] [Nontrivial V] (f : ι → Module.End K V)
    (hcomm : Pairwise fun i j ↦ Commute (f i) (f j)) :
    ∃ (χ : ι → K) (v : V), v ≠ 0 ∧ ∀ i, v ∈ (f i).eigenspace (χ i) :=
  exists_jointEigenvector_of_pairwise_commute f hcomm fun i ↦
    Module.End.iSup_maxGenEigenspace_eq_top (f i)

/-- A pairwise-commuting family of triangularizable endomorphisms has a nonzero joint
eigenspace. -/
theorem exists_iInf_eigenspace_ne_bot_of_pairwise_commute [FiniteDimensional K V] [Nontrivial V]
    (f : ι → Module.End K V) (hcomm : Pairwise fun i j ↦ Commute (f i) (f j))
    (htri : ∀ i, ⨆ μ, (f i).maxGenEigenspace μ = ⊤) :
    ∃ χ : ι → K, (⨅ i, (f i).eigenspace (χ i)) ≠ ⊥ := by
  obtain ⟨χ, v, hv, hv_mem⟩ := exists_jointEigenvector_of_pairwise_commute f hcomm htri
  exact ⟨χ, (Submodule.ne_bot_iff _).mpr ⟨v, (Submodule.mem_iInf _).mpr hv_mem, hv⟩⟩

/-- Over an algebraically closed field, a pairwise-commuting family of endomorphisms has a
nonzero joint eigenspace. -/
theorem exists_iInf_eigenspace_ne_bot_of_pairwise_commute_of_isAlgClosed [IsAlgClosed K]
    [FiniteDimensional K V] [Nontrivial V] (f : ι → Module.End K V)
    (hcomm : Pairwise fun i j ↦ Commute (f i) (f j)) :
    ∃ χ : ι → K, (⨅ i, (f i).eigenspace (χ i)) ≠ ⊥ :=
  exists_iInf_eigenspace_ne_bot_of_pairwise_commute f hcomm fun i ↦
    Module.End.iSup_maxGenEigenspace_eq_top (f i)

variable {G : Type w} [Group G]

/-- Every nonzero finite-dimensional representation with pairwise-commuting triangularizable
image has a joint eigenvector, and its eigenvalues form a unit-valued character. -/
theorem exists_unitHom_jointEigenvector_of_pairwise_commute [FiniteDimensional K V] [Nontrivial V]
    (ρ : G →* Module.End K V) (hcomm : Pairwise fun g h ↦ Commute (ρ g) (ρ h))
    (htri : ∀ g, ⨆ μ, (ρ g).maxGenEigenspace μ = ⊤) :
    ∃ (χ : G →* Kˣ) (v : V), v ≠ 0 ∧ ∀ g, ρ g v = (χ g : K) • v := by
  obtain ⟨χ, v, hv, hv_mem⟩ :=
    exists_jointEigenvector_of_pairwise_commute (fun g ↦ ρ g) hcomm htri
  let χ' : G →* Kˣ :=
    ρ.unitHomOfJointEigenvector χ v hv hv_mem
  refine ⟨χ', v, hv, fun g ↦ ?_⟩
  rw [MonoidHom.unitHomOfJointEigenvector_apply]
  exact Module.End.mem_eigenspace_iff.mp (hv_mem g)

/-- Over an algebraically closed field, every nonzero finite-dimensional representation with
pairwise-commuting image has a joint eigenvector whose eigenvalues form a unit-valued character. -/
theorem exists_unitHom_jointEigenvector_of_pairwise_commute_of_isAlgClosed [IsAlgClosed K]
    [FiniteDimensional K V] [Nontrivial V] (ρ : G →* Module.End K V)
    (hcomm : Pairwise fun g h ↦ Commute (ρ g) (ρ h)) :
    ∃ (χ : G →* Kˣ) (v : V), v ≠ 0 ∧ ∀ g, ρ g v = (χ g : K) • v :=
  exists_unitHom_jointEigenvector_of_pairwise_commute ρ hcomm fun g ↦
    Module.End.iSup_maxGenEigenspace_eq_top (ρ g)

/-- A group representation with pairwise-commuting triangularizable image has a nonzero joint
eigenspace indexed by a unit-valued character. -/
theorem exists_unitHom_iInf_eigenspace_ne_bot_of_pairwise_commute [FiniteDimensional K V]
    [Nontrivial V] (ρ : G →* Module.End K V)
    (hcomm : Pairwise fun g h ↦ Commute (ρ g) (ρ h))
    (htri : ∀ g, ⨆ μ, (ρ g).maxGenEigenspace μ = ⊤) :
    ∃ χ : G →* Kˣ, (⨅ g, (ρ g).eigenspace (χ g)) ≠ ⊥ := by
  obtain ⟨χ, v, hv, heigen⟩ :=
    exists_unitHom_jointEigenvector_of_pairwise_commute ρ hcomm htri
  refine ⟨χ, (Submodule.ne_bot_iff _).mpr ⟨v, (Submodule.mem_iInf _).mpr fun g ↦ ?_, hv⟩⟩
  exact Module.End.mem_eigenspace_iff.mpr (heigen g)

/-- Over an algebraically closed field, a group representation with pairwise-commuting image has a
nonzero joint eigenspace indexed by a unit-valued character. -/
theorem exists_unitHom_iInf_eigenspace_ne_bot_of_pairwise_commute_of_isAlgClosed [IsAlgClosed K]
    [FiniteDimensional K V] [Nontrivial V] (ρ : G →* Module.End K V)
    (hcomm : Pairwise fun g h ↦ Commute (ρ g) (ρ h)) :
    ∃ χ : G →* Kˣ, (⨅ g, (ρ g).eigenspace (χ g)) ≠ ⊥ :=
  exists_unitHom_iInf_eigenspace_ne_bot_of_pairwise_commute ρ hcomm fun g ↦
    Module.End.iSup_maxGenEigenspace_eq_top (ρ g)

/-- For a group representation with pairwise-commuting triangularizable image, there is a
one-dimensional submodule and a unit-valued character through which the group acts on it. -/
theorem exists_unitHom_submodule_finrank_eq_one_of_pairwise_commute [FiniteDimensional K V]
    [Nontrivial V] (ρ : G →* Module.End K V)
    (hcomm : Pairwise fun g h ↦ Commute (ρ g) (ρ h))
    (htri : ∀ g, ⨆ μ, (ρ g).maxGenEigenspace μ = ⊤) :
    ∃ (χ : G →* Kˣ) (p : Submodule K V), Module.finrank K p = 1 ∧
      ∀ g, ∀ x ∈ p, ρ g x = (χ g : K) • x := by
  obtain ⟨χ, v, hv, heigen⟩ :=
    exists_unitHom_jointEigenvector_of_pairwise_commute ρ hcomm htri
  refine ⟨χ, K ∙ v, finrank_span_singleton hv, fun g x hx ↦ ?_⟩
  rw [Submodule.mem_span_singleton] at hx
  obtain ⟨a, rfl⟩ := hx
  simp only [map_smul, heigen, smul_smul, mul_comm]

/-- Over an algebraically closed field, a group representation with pairwise-commuting image has a
one-dimensional submodule and a unit-valued character through which the group acts on it. -/
theorem exists_unitHom_submodule_finrank_eq_one_of_pairwise_commute_of_isAlgClosed
    [IsAlgClosed K] [FiniteDimensional K V] [Nontrivial V] (ρ : G →* Module.End K V)
    (hcomm : Pairwise fun g h ↦ Commute (ρ g) (ρ h)) :
    ∃ (χ : G →* Kˣ) (p : Submodule K V), Module.finrank K p = 1 ∧
      ∀ g, ∀ x ∈ p, ρ g x = (χ g : K) • x :=
  exists_unitHom_submodule_finrank_eq_one_of_pairwise_commute ρ hcomm fun g ↦
    Module.End.iSup_maxGenEigenspace_eq_top (ρ g)

end

end TauCeti

section

variable {K E T ι : Type*} [Field K] [IsAlgClosed K] [AddCommGroup E] [Module K E] [Monoid T]

/-- Over an algebraically closed field, if a monoid homomorphism `ρ : T →* Module.End K E` has
pairwise-commuting image and preserves a finite-dimensional submodule `S`, then any nonzero vector
`x ∈ S` with prescribed `ρ (u i)`-eigenvalues `τ i` yields a nonzero joint eigenvector `y ∈ S`
whose monoid character `χ : T →* K` satisfies `χ (u i) = τ i`. -/
theorem MonoidHom.exists_jointEigenvector_mem_of_apply_eq_smul
    (ρ : T →* Module.End K E) (hcomm : ∀ t t' : T, Commute (ρ t) (ρ t'))
    (S : Submodule K E) [FiniteDimensional K S] (hS : ∀ t : T, Set.MapsTo (ρ t) S S)
    (u : ι → T) (τ : ι → K) {x : E} (hxS : x ∈ S) (hx : x ≠ 0)
    (hτ : ∀ i : ι, ρ (u i) x = τ i • x) :
    ∃ (χ : T →* K) (y : E), y ∈ S ∧ y ≠ 0 ∧ (∀ t : T, ρ t y = χ t • y) ∧
      ∀ i : ι, χ (u i) = τ i := by
  let M : Submodule K E := S ⊓ ⨅ i : ι, (ρ (u i)).eigenspace (τ i)
  have hM_fin : FiniteDimensional K M := Submodule.finiteDimensional_of_le inf_le_left
  have hxM : x ∈ M :=
    ⟨hxS, (Submodule.mem_iInf _).mpr fun i ↦ Module.End.mem_eigenspace_iff.mpr (hτ i)⟩
  have hM_nontriv : Nontrivial M :=
    ⟨⟨⟨x, hxM⟩, 0, fun h ↦ hx (congrArg Subtype.val h)⟩⟩
  have hM_maps (t : T) : Set.MapsTo (ρ t) M M := fun v ⟨hvS, hvE⟩ ↦
    ⟨hS t hvS, (Submodule.mem_iInf _).mpr fun i ↦
      Module.End.mapsTo_genEigenspace_of_comm (hcomm (u i) t) (τ i) 1
        ((Submodule.mem_iInf _).mp hvE i)⟩
  let f : T → Module.End K M := fun t ↦ (ρ t).restrict (hM_maps t)
  have hf_comm : Pairwise fun t t' : T ↦ Commute (f t) (f t') :=
    fun t t' _ ↦ LinearMap.restrict_commute (hcomm t t') (hM_maps t) (hM_maps t')
  obtain ⟨χ₀, v, hv_ne, hv_eig⟩ :=
    TauCeti.exists_jointEigenvector_of_pairwise_commute_of_isAlgClosed f hf_comm
  have hv_apply (t : T) : ρ t v.val = χ₀ t • v.val :=
    congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp (hv_eig t))
  have hv_val_ne : v.val ≠ 0 := Submodule.coe_eq_zero.not.mpr hv_ne
  have hv_mem (t : T) : v.val ∈ (ρ t).eigenspace (χ₀ t) :=
    Module.End.mem_eigenspace_iff.mpr (hv_apply t)
  let χ : T →* K :=
    { toFun := χ₀
      map_one' := ρ.eigenvalue_one_of_jointEigenvector χ₀ v.val hv_val_ne hv_mem
      map_mul' := ρ.eigenvalue_mul_of_jointEigenvector χ₀ v.val hv_val_ne hv_mem }
  refine ⟨χ, v.val, v.property.left, hv_val_ne, hv_apply, fun i ↦ ?_⟩
  have hvi : ρ (u i) v.val = τ i • v.val :=
    Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp v.property.right i)
  exact smul_left_injective K hv_val_ne ((hv_apply (u i)).symm.trans hvi)

end
