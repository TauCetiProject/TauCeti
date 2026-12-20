/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.LocallyFinite

import TauCeti.LinearAlgebra.Pi

/-!
# Hom spaces and endomorphism algebras of `U_q(sl₂)`-modules

At a generic parameter `q` (nonzero and not a root of unity), a locally finite `UqSl2 q`-module
`V` is canonically `⨁_(m,ε) L_m^ε ⊗ Hom_U(L_m^ε, V)`, by evaluation
(`TauCeti.UqSl2.ladderModuleTensorHomEquiv`). The multiplicity space `Hom_U(L_m^ε, V)` of the
signed ladder module `L_m^ε` carries all the information about maps out of `V`: a
`UqSl2 q`-linear map `g : V → W` is determined by, and can be prescribed through, the linear maps
`φ ↦ g ∘ φ` it induces between multiplicity spaces. This file records the two classical
consequences.

* The commutant of `UqSl2 q` on `V` is a product of full endomorphism algebras,
  `End_U(V) ≃ ∏_(m,ε) End_ℂ(Hom_U(L_m^ε, V))`, for any locally finite `V`, with no
  finite-dimensionality assumption on `V` or its multiplicity spaces. When the multiplicity
  spaces are finite-dimensional, for instance when `V` is, this reads
  `End_U(V) ≃ ∏_(m,ε) M_a(ℂ)`, where `a = dim Hom_U(L_m^ε, V)` is the multiplicity of `L_m^ε` in
  `V`; for finite-dimensional `V` only finitely many factors are nonzero.
* For finite-dimensional `V`, and `W` finite-dimensional or more generally with finite-dimensional
  multiplicity spaces,
  `dim Hom_U(V, W) = ∑_(m,ε) dim Hom_U(L_m^ε, V) · dim Hom_U(L_m^ε, W)`.

Both are the specializations of the general statements for a semisimple module over an
algebraically closed field, `TauCeti.endAlgEquivPiEnd`,
`TauCeti.nonempty_end_algEquiv_pi_matrix` and `TauCeti.finrank_linearMap_eq_finsum`, to the
complete list of finite-dimensional simple `UqSl2 q`-modules supplied by the classification.

## Main results

* `TauCeti.UqSl2.linearMapEquivPiLinearMapLadderModule`: maps out of a locally finite module are
  families of linear maps between signed ladder multiplicity spaces.
* `TauCeti.UqSl2.endAlgEquivPiEndLadderModule`: at a generic parameter, the endomorphism
  algebra of a locally finite module is the product of the endomorphism algebras of its
  multiplicity spaces.
* `TauCeti.UqSl2.nonempty_end_algEquiv_pi_matrix_ladderModule`: at a generic parameter, the
  endomorphism algebra of a locally finite module with finite-dimensional multiplicity spaces is a
  product of full matrix algebras whose sizes are the multiplicities.
* `TauCeti.UqSl2.finrank_linearMap_eq_finsum_ladderModule`: at a generic parameter, the dimension
  of the space of maps between finite-dimensional modules is the sum over `(m, ε)` of the products
  of the multiplicities of `L_m^ε`.

* `TauCeti.UqSl2.linearMap_ladderModule_eq_zero_of_finrank_le`: a signed ladder whose degree
  is at least the finite target dimension has no nonzero module map into that target.
* `TauCeti.UqSl2.finiteDimensional_linearMap_of_supported_ladderModule`: supported target
  finiteness makes the actual finite-source Hom space finite-dimensional.
* `TauCeti.UqSl2.finrank_linearMap_eq_sum_fin_ladderModule`: the Hom dimension is a finite sum
  below the source dimension; target multiplicities need only be finite where the source
  multiplicity is nonzero.

## References

* A. Virelizier, *Quantum groups*, Section 3, for the finite-dimensional representation theory of
  `U_q(sl₂)` at a generic parameter.
* C. W. Curtis and I. Reiner, *Representation Theory of Finite Groups and Associative Algebras*,
  §25, for the endomorphism algebra of a semisimple module.
-/

public section

namespace TauCeti.UqSl2

variable {q : ℂ} [Fact (q ≠ 0)]
  {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (UqSl2 q) V] [IsScalarTower ℂ (UqSl2 q) V]
  {W : Type*} [AddCommGroup W] [Module ℂ W] [Module (UqSl2 q) W] [IsScalarTower ℂ (UqSl2 q) W]

/-- At a generic parameter, postcomposition identifies maps out of a locally finite module
with families of linear maps between its signed ladder multiplicity spaces. The target `W` is
arbitrary, and the multiplicity spaces may be infinite-dimensional. -/
noncomputable def linearMapEquivPiLinearMapLadderModule (hq : IsGenericQuantumParameter q)
    [IsLocallyFiniteModule ℂ (UqSl2 q) V] :
    (V →ₗ[UqSl2 q] W) ≃ₗ[ℂ] Π p : ℕ × ℤˣ,
      (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V) →ₗ[ℂ]
        (LadderModule q p.1 p.2 →ₗ[UqSl2 q] W) :=
  have := isSemisimpleModule_of_isLocallyFiniteModule hq (V := V)
  have (p : ℕ × ℤˣ) := LadderModule.isSimpleModule (m := p.1) (ε := p.2) hq
  linearMapEquivPiLinearMap ℂ (fun p : ℕ × ℤˣ => LadderModule q p.1 p.2)
    (fun _ _ => LadderModule.eq_of_nonempty_linearEquiv hq)
    (fun N _ => exists_linearEquiv_ladderModule_of_isLocallyFiniteModule hq (V := N))

/-- `linearMapEquivPiLinearMapLadderModule` acts by postcomposition on each multiplicity space. -/
@[simp]
-- Avoid indexing on the projections `p.1` and `p.2` in the type of the multiplicity-space map,
-- which `simp` reduces for an explicit label `(m, ε)`.
theorem linearMapEquivPiLinearMapLadderModule_apply (hq : IsGenericQuantumParameter q)
    [IsLocallyFiniteModule ℂ (UqSl2 q) V] (g : V →ₗ[UqSl2 q] W) (p : ℕ × ℤˣ)
    (φ : LadderModule q p.1 p.2 →ₗ[UqSl2 q] V) :
    DFunLike.coe (F := no_index _) (α := no_index _)
      (linearMapEquivPiLinearMapLadderModule hq g p) φ = g ∘ₗ φ := by
  simp [linearMapEquivPiLinearMapLadderModule]

/-- The map prescribed by `T` on multiplicity spaces sends `φ v` to `T (m, ε) φ v`. -/
@[simp]
theorem linearMapEquivPiLinearMapLadderModule_symm_apply_apply (hq : IsGenericQuantumParameter q)
    [IsLocallyFiniteModule ℂ (UqSl2 q) V]
    (T : Π p : ℕ × ℤˣ, (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V) →ₗ[ℂ]
      (LadderModule q p.1 p.2 →ₗ[UqSl2 q] W)) {m : ℕ} {ε : ℤˣ}
    (φ : LadderModule q m ε →ₗ[UqSl2 q] V) (v : LadderModule q m ε) :
    (linearMapEquivPiLinearMapLadderModule hq).symm T (φ v) = T (m, ε) φ v := by
  have := isSemisimpleModule_of_isLocallyFiniteModule hq (V := V)
  have (p : ℕ × ℤˣ) := LadderModule.isSimpleModule (m := p.1) (ε := p.2) hq
  exact linearMapEquivPiLinearMap_symm_apply_apply ℂ
    (fun p : ℕ × ℤˣ => LadderModule q p.1 p.2)
    (fun _ _ => LadderModule.eq_of_nonempty_linearEquiv hq)
    (fun N _ => exists_linearEquiv_ladderModule_of_isLocallyFiniteModule hq (V := N)) T
    (j := (m, ε)) φ v

/-- **The commutant of a locally finite module.** At a generic parameter, postcomposition
identifies the endomorphism algebra of a locally finite `UqSl2 q`-module `V` with the product over
`(m, ε)` of the full endomorphism algebras of the multiplicity spaces `Hom_U(L_m^ε, V)`. These may
be infinite-dimensional. -/
noncomputable def endAlgEquivPiEndLadderModule (hq : IsGenericQuantumParameter q)
    [IsLocallyFiniteModule ℂ (UqSl2 q) V] :
    Module.End (UqSl2 q) V ≃ₐ[ℂ]
      Π p : ℕ × ℤˣ, Module.End ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V) :=
  .ofLinearEquiv (linearMapEquivPiLinearMapLadderModule (V := V) (W := V) hq)
    fun _ _ => by ext; simp

/-- `endAlgEquivPiEndLadderModule` sends an endomorphism `g` to postcomposition by `g` on every
multiplicity space. -/
@[simp]
-- Avoid indexing on the projections `p.1` and `p.2` in the type of the multiplicity-space map,
-- which `simp` reduces for an explicit label `(m, ε)`.
theorem endAlgEquivPiEndLadderModule_apply (hq : IsGenericQuantumParameter q)
    [IsLocallyFiniteModule ℂ (UqSl2 q) V] (g : Module.End (UqSl2 q) V) (p : ℕ × ℤˣ)
    (φ : LadderModule q p.1 p.2 →ₗ[UqSl2 q] V) :
    DFunLike.coe (F := no_index _) (α := no_index _)
      (endAlgEquivPiEndLadderModule hq g p) φ = g ∘ₗ φ := by
  simpa only [endAlgEquivPiEndLadderModule, AlgEquiv.ofLinearEquiv_apply] using
    linearMapEquivPiLinearMapLadderModule_apply hq g p φ

/-- The endomorphism with prescribed action `T` on the multiplicity spaces sends the value `φ v`
of `φ : L_m^ε → V` to `T (m, ε) φ v`. -/
@[simp]
theorem endAlgEquivPiEndLadderModule_symm_apply_apply (hq : IsGenericQuantumParameter q)
    [IsLocallyFiniteModule ℂ (UqSl2 q) V]
    (T : Π p : ℕ × ℤˣ, Module.End ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V)) {m : ℕ} {ε : ℤˣ}
    (φ : LadderModule q m ε →ₗ[UqSl2 q] V) (v : LadderModule q m ε) :
    (endAlgEquivPiEndLadderModule hq).symm T (φ v) = T (m, ε) φ v :=
  linearMapEquivPiLinearMapLadderModule_symm_apply_apply hq T φ v

/-- **The endomorphism algebra with finite multiplicities.** At a generic parameter, the
endomorphism algebra of a locally finite `UqSl2 q`-module `V` with finite-dimensional
multiplicity spaces, for instance a finite-dimensional one, is the product over `(m, ε)` of the
full matrix algebras `M_a(ℂ)`, where `a = dim Hom_U(L_m^ε, V)` is the multiplicity of `L_m^ε`
in `V`. If `V` is finite-dimensional, all but finitely many factors are the zero ring. -/
theorem nonempty_end_algEquiv_pi_matrix_ladderModule (hq : IsGenericQuantumParameter q)
    [IsLocallyFiniteModule ℂ (UqSl2 q) V]
    [∀ p : ℕ × ℤˣ, FiniteDimensional ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V)] :
    Nonempty (Module.End (UqSl2 q) V ≃ₐ[ℂ] Π p : ℕ × ℤˣ,
      Matrix (Fin (Module.finrank ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V)))
        (Fin (Module.finrank ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V))) ℂ) := by
  have := isSemisimpleModule_of_isLocallyFiniteModule hq (V := V)
  have (p : ℕ × ℤˣ) := LadderModule.isSimpleModule (m := p.1) (ε := p.2) hq
  exact nonempty_end_algEquiv_pi_matrix ℂ (fun p : ℕ × ℤˣ => LadderModule q p.1 p.2)
    (fun _ _ => LadderModule.eq_of_nonempty_linearEquiv hq)
    (fun N _ => exists_linearEquiv_ladderModule_of_isLocallyFiniteModule hq (V := N))

/-- **The dimension of a hom space.** At a generic parameter, for a finite-dimensional
`UqSl2 q`-module `V` and a `UqSl2 q`-module `W` with finite-dimensional multiplicity spaces, for
instance a finite-dimensional one,
`dim Hom_U(V, W) = ∑_(m,ε) dim Hom_U(L_m^ε, V) · dim Hom_U(L_m^ε, W)`: the multiplicities of
each signed ladder module `L_m^ε` in `V` and in `W` multiply, and only finitely many terms are
nonzero. -/
theorem finrank_linearMap_eq_finsum_ladderModule (hq : IsGenericQuantumParameter q)
    [FiniteDimensional ℂ V]
    [∀ p : ℕ × ℤˣ, FiniteDimensional ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] W)] :
    Module.finrank ℂ (V →ₗ[UqSl2 q] W) =
      ∑ᶠ p : ℕ × ℤˣ, Module.finrank ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V) *
        Module.finrank ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] W) := by
  have := isSemisimpleModule_of_finiteDimensional hq (V := V)
  have (p : ℕ × ℤˣ) := LadderModule.isSimpleModule (m := p.1) (ε := p.2) hq
  exact finrank_linearMap_eq_finsum ℂ (fun p : ℕ × ℤˣ => LadderModule q p.1 p.2)
    (fun _ _ => LadderModule.eq_of_nonempty_linearEquiv hq)
    (fun N _ => exists_linearEquiv_ladderModule_of_isLocallyFiniteModule hq (V := N))

section FiniteSource

variable [FiniteDimensional ℂ V]

/-- A signed ladder of degree at least `dim V` has no nonzero module map into `V`. -/
theorem linearMap_ladderModule_eq_zero_of_finrank_le (hq : IsGenericQuantumParameter q)
    {m : ℕ} {ε : ℤˣ} (hm : Module.finrank ℂ V ≤ m)
    (φ : LadderModule q m ε →ₗ[UqSl2 q] V) : φ = 0 := by
  by_contra hφ
  have := LadderModule.isSimpleModule (m := m) (ε := ε) hq
  have hinj := LinearMap.injective_of_ne_zero hφ
  have hdim := LinearMap.finrank_le_finrank_of_injective (f := φ.restrictScalars ℂ) hinj
  rw [LadderModule.finrank_eq] at hdim
  exact Nat.not_succ_le_self m (hdim.trans hm)

private abbrev MultiplicityComponent (p : ℕ × ℤˣ) :=
  (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V) →ₗ[ℂ]
    (LadderModule q p.1 p.2 →ₗ[UqSl2 q] W)

private theorem source_cutoff_subsingleton (hq : IsGenericQuantumParameter q)
    (p : ℕ × ℤˣ) (hp : Module.finrank ℂ V ≤ p.1) :
    Subsingleton (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V) := ⟨fun a b => by
  rw [linearMap_ladderModule_eq_zero_of_finrank_le hq hp a,
    linearMap_ladderModule_eq_zero_of_finrank_le hq hp b]⟩

private theorem component_finite
    (hW : ∀ p : Fin (Module.finrank ℂ V) × ℤˣ,
      Module.finrank ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V) ≠ 0 →
      FiniteDimensional ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] W))
    (hq : IsGenericQuantumParameter q) (p : ℕ × ℤˣ) :
    FiniteDimensional ℂ (MultiplicityComponent (q := q) (V := V) (W := W) p) := by
  by_cases hp : p.1 < Module.finrank ℂ V
  · have : FiniteDimensional ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V) :=
      .of_injective (LinearMap.restrictScalarsₗ (R := ℂ) (S := UqSl2 q) (R₁ := ℂ)
        (M := LadderModule q p.1 p.2) (N := V)) (LinearMap.restrictScalars_injective ℂ)
    by_cases hs : Module.finrank ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V) = 0
    · have : Subsingleton (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V) :=
        Module.finrank_zero_iff.mp hs
      infer_instance
    · have : FiniteDimensional ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] W) :=
        hW (⟨p.1, hp⟩, p.2) hs
      infer_instance
  · have := source_cutoff_subsingleton hq p (Nat.le_of_not_gt hp)
    infer_instance

private theorem component_finrank (p : ℕ × ℤˣ) :
    Module.finrank ℂ (MultiplicityComponent (q := q) (V := V) (W := W) p) =
      Module.finrank ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V) *
        Module.finrank ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] W) := by
  have : FiniteDimensional ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V) :=
    .of_injective (LinearMap.restrictScalarsₗ (R := ℂ) (S := UqSl2 q) (R₁ := ℂ)
      (M := LadderModule q p.1 p.2) (N := V)) (LinearMap.restrictScalars_injective ℂ)
  exact Module.finrank_linearMap ℂ ℂ _ _

private theorem component_support_finite (hq : IsGenericQuantumParameter q) :
    {p : ℕ × ℤˣ | Nontrivial (MultiplicityComponent (q := q) (V := V) (W := W) p)}.Finite := by
  classical
  let s := Finset.range (Module.finrank ℂ V) ×ˢ (Finset.univ : Finset ℤˣ)
  refine s.finite_toSet.subset ?_
  intro p hp
  have hlt : p.1 < Module.finrank ℂ V := by
    by_contra h
    have := source_cutoff_subsingleton hq p (Nat.le_of_not_gt h)
    exact not_nontrivial (MultiplicityComponent (q := q) (V := V) (W := W) p) hp
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hlt, Finset.mem_univ _⟩

private theorem finite_coefficient_sum (hq : IsGenericQuantumParameter q) :
    (∑ᶠ p : ℕ × ℤˣ, Module.finrank ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V) *
      Module.finrank ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] W)) =
    ∑ p : Fin (Module.finrank ℂ V) × ℤˣ,
      Module.finrank ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V) *
        Module.finrank ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] W) := by
  classical
  let f : ℕ × ℤˣ → ℕ := fun p =>
    Module.finrank ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V) *
      Module.finrank ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] W)
  let s := Finset.range (Module.finrank ℂ V) ×ˢ (Finset.univ : Finset ℤˣ)
  have hf : Function.support f ⊆ (s : Set (ℕ × ℤˣ)) := by
    intro p hp
    change f p ≠ 0 at hp
    by_contra hn
    have hm : Module.finrank ℂ V ≤ p.1 := by
      apply Nat.le_of_not_gt
      intro h
      exact hn (Finset.mem_product.mpr ⟨Finset.mem_range.mpr h, Finset.mem_univ _⟩)
    have := source_cutoff_subsingleton hq p hm
    exact hp (by simp [f, Module.finrank_zero_of_subsingleton])
  have hsum := finsum_eq_sum_of_support_subset f hf
  change (∑ᶠ p : ℕ × ℤˣ, f p) =
    ∑ p : Fin (Module.finrank ℂ V) × ℤˣ, f (p.1, p.2)
  rw [Fintype.sum_prod_type]
  rw [Fin.sum_univ_eq_sum_range (fun m : ℕ => ∑ ε : ℤˣ, f (m, ε))]
  simpa only [s, Finset.sum_product] using hsum

/-- Supported finite target multiplicities make the actual finite-source Hom space finite. -/
theorem finiteDimensional_linearMap_of_supported_ladderModule
    (hW : ∀ p : Fin (Module.finrank ℂ V) × ℤˣ,
      Module.finrank ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V) ≠ 0 →
      FiniteDimensional ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] W))
    (hq : IsGenericQuantumParameter q) : FiniteDimensional ℂ (V →ₗ[UqSl2 q] W) := by
  classical
  have (p : ℕ × ℤˣ) := component_finite (V := V) (W := W) hW hq p
  have hs := component_support_finite (V := V) (W := W) hq
  have (i : {x // x ∉ hs.toFinset}) :
      Subsingleton (MultiplicityComponent (q := q) (V := V) (W := W) i) :=
    not_nontrivial_iff_subsingleton.mp (by simpa using i.property)
  let e := (linearMapEquivPiLinearMapLadderModule (V := V) (W := W) hq).trans
    (LinearEquiv.piEquivPiSubtypeProd ℂ (· ∈ hs.toFinset)
      (MultiplicityComponent (q := q) (V := V) (W := W)))
  exact FiniteDimensional.of_injective e.toLinearMap e.injective

/-- The Hom dimension needs finite target multiplicities only at nonzero source multiplicities. -/
theorem finrank_linearMap_eq_sum_fin_ladderModule
    (hW : ∀ p : Fin (Module.finrank ℂ V) × ℤˣ,
      Module.finrank ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V) ≠ 0 →
      FiniteDimensional ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] W))
    (hq : IsGenericQuantumParameter q) :
    Module.finrank ℂ (V →ₗ[UqSl2 q] W) =
      ∑ p : Fin (Module.finrank ℂ V) × ℤˣ,
        Module.finrank ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V) *
          Module.finrank ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] W) := by
  have (p : ℕ × ℤˣ) := component_finite (V := V) (W := W) hW hq p
  rw [(linearMapEquivPiLinearMapLadderModule hq).finrank_eq,
    TauCeti.finrank_pi_eq_finsum _ (component_support_finite (V := V) (W := W) hq)]
  simp_rw [component_finrank (V := V) (W := W)]
  exact finite_coefficient_sum hq

end FiniteSource

end TauCeti.UqSl2
