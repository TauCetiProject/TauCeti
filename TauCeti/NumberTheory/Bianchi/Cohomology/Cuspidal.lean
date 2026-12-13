/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Projectivization.Action
public import TauCeti.Algebra.Group.TypeTags.Hom
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Cuspidal cohomology of subgroups of `GL₂(K)`

Let `K` be a field and `Γ ≤ GL₂(K)` a subgroup. The group `GL₂(K)` acts on the projective line
`ℙ¹(K) = ℙ K (Fin 2 → K)`, whose points are the **cusps**, and the stabiliser `Γ_c` of a cusp `c`
is its cusp stabiliser. For a trivial representation `A` of `Γ`, the **cuspidal** (or parabolic)
part of `H¹(Γ, A)` is the common kernel of the restrictions to the cusp stabilisers,
`H¹_cusp(Γ, A) = ⋂_c ker (H¹(Γ, A) → H¹(Γ_c, A))`.
For an imaginary quadratic field `K`, `Γ` a congruence subgroup of `GL₂(𝓞_K)` and `A = ℂ`, this is
the space of weight-two cohomological Bianchi modular forms: by the Eichler–Shimura–Harder
isomorphism it is the space of cuspidal harmonic `1`-forms on hyperbolic three-space invariant
under `Γ`.

For trivial coefficients `H¹(Γ, A)` is the module `Hom(Γ, A)` of additive characters
(`groupCohomology.H1IsoOfIsTrivial`), and restriction to a subgroup is precomposition with its
inclusion (`groupCohomology.H1IsoOfIsTrivial_hom_map`). So the cuspidal part is defined
here on the character side, as the characters vanishing on every cusp stabiliser, and transported
to `H¹`; `TauCeti.Bianchi.cuspidalH1_eq_iInf_ker` recovers the kernel description.

Two reductions make the condition checkable. Since `Γ_{γ c} = γ Γ_c γ⁻¹` and a character into a
commutative group is invariant under conjugation, it suffices to test one cusp in each `Γ`-orbit.
And a character into a torsion-free group vanishes on a group once it vanishes on a subgroup of
finite index, so each `Γ_c` may be replaced by any finite-index subgroup. For instance, for
`Γ ≤ GL₂(𝓞_K)` with `K` imaginary quadratic, whose unit group is finite, the translation subgroup of
each `Γ_c` has finite index (`TauCeti.Gamma0Component.relIndex_map_toGL_lineStab_ne_zero`, applied
in `TauCeti.Bianchi.mem_cuspidalH1_iff_lineStab`).

## Main definitions

* `TauCeti.Bianchi.cuspidalHom K Γ R A`: the characters `Γ → A` vanishing on every cusp
  stabiliser, an `R`-submodule of `Additive Γ →+ A`.
* `TauCeti.Bianchi.cuspidalH1 K A`: the cuspidal part of `H¹(Γ, A)` for a trivial
  representation `A` of `Γ`.
* `TauCeti.Bianchi.cuspidalH1Equiv K A`: the identification of `H¹_cusp(Γ, A)` with the cuspidal
  characters.

## Main results

* `TauCeti.Bianchi.mem_cuspidalHom_iff_of_forall_exists_smul_mem` and
  `TauCeti.Bianchi.mem_cuspidalHom_iff_forall_out`: one cusp in each `Γ`-orbit suffices.
* `TauCeti.Bianchi.mem_cuspidalHom_iff_of_relIndex_ne_zero`: for torsion-free coefficients, the
  cusp stabilisers may be replaced by subgroups of finite index.
* `TauCeti.Bianchi.cuspidalH1_eq_iInf_ker`: `H¹_cusp(Γ, A)` is the intersection of the kernels of
  the restrictions to the cusp stabilisers.
* `TauCeti.Bianchi.mem_cuspidalH1_iff_forall_out` and
  `TauCeti.Bianchi.mem_cuspidalH1_iff_of_relIndex_ne_zero`: the two reductions in cohomology.

## References

* M. H. Sengun, *Arithmetic aspects of Bianchi groups*, in *Computations with Modular Forms*,
  Contrib. Math. Comput. Sci. 6, Springer, 2014, §3.
-/

public section

universe u v w

open groupCohomology CategoryTheory MulAction
open scoped LinearAlgebra.Projectivization

namespace TauCeti.Bianchi

variable (K : Type u) [Field K]

section Hom

variable (Γ : Subgroup (GL (Fin 2) K)) (R : Type v) (A : Type w) [Semiring R] [AddCommMonoid A]
  [Module R A]

/-- The **cuspidal characters** of `Γ ≤ GL₂(K)` with values in `A`: the additive characters
`Γ → A` vanishing on the stabiliser `Γ_c` of every cusp `c ∈ ℙ¹(K)`. -/
def cuspidalHom : Submodule R (Additive Γ →+ A) where
  carrier := {φ | ∀ c : ℙ K (Fin 2 → K), ∀ γ ∈ stabilizer Γ c, φ (Additive.ofMul γ) = 0}
  add_mem' hφ hψ c γ hγ := by simp [hφ c γ hγ, hψ c γ hγ]
  zero_mem' _ _ _ := rfl
  smul_mem' r φ hφ c γ hγ := by simp [hφ c γ hγ]

variable {K Γ R A}

/-- A character is cuspidal iff it vanishes on the stabiliser of every cusp. -/
@[simp]
theorem mem_cuspidalHom_iff {φ : Additive Γ →+ A} :
    φ ∈ cuspidalHom K Γ R A ↔
      ∀ c : ℙ K (Fin 2 → K), ∀ γ ∈ stabilizer Γ c, φ (Additive.ofMul γ) = 0 :=
  Iff.rfl

/-- **One cusp in each orbit suffices.** If every `Γ`-orbit on `ℙ¹(K)` meets `s`, a character is
cuspidal iff it vanishes on the stabilisers of the cusps in `s`. -/
theorem mem_cuspidalHom_iff_of_forall_exists_smul_mem {s : Set (ℙ K (Fin 2 → K))}
    (hs : ∀ c, ∃ γ : Γ, γ • c ∈ s) {φ : Additive Γ →+ A} :
    φ ∈ cuspidalHom K Γ R A ↔ ∀ c ∈ s, ∀ γ ∈ stabilizer Γ c, φ (Additive.ofMul γ) = 0 := by
  refine ⟨fun h c _ ↦ h c, fun h c δ hδ ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := hs c
  -- `γ δ γ⁻¹` fixes `γ • c`, and a character into a commutative monoid is invariant under
  -- conjugation
  have hmem : γ * δ * γ⁻¹ ∈ stabilizer Γ (γ • c) := by
    rw [mem_stabilizer_iff] at hδ ⊢
    simp [mul_smul, hδ]
  rw [← h _ hγ _ hmem, φ.map_ofMul_conj]

/-- A character is cuspidal iff it vanishes on the stabiliser of a chosen representative of each
`Γ`-orbit of cusps. -/
theorem mem_cuspidalHom_iff_forall_out {φ : Additive Γ →+ A} :
    φ ∈ cuspidalHom K Γ R A ↔
      ∀ c : orbitRel.Quotient Γ (ℙ K (Fin 2 → K)), ∀ γ ∈ stabilizer Γ c.out,
        φ (Additive.ofMul γ) = 0 := by
  rw [mem_cuspidalHom_iff_of_forall_exists_smul_mem
    (s := Set.range (Quotient.out : orbitRel.Quotient Γ (ℙ K (Fin 2 → K)) → _)) fun c ↦ ?_,
    Set.forall_mem_range]
  obtain ⟨γ, hγ⟩ : (⟦c⟧ : orbitRel.Quotient Γ (ℙ K (Fin 2 → K))).out ∈ orbit Γ c :=
    orbitRel_apply.1 (Quotient.mk_out c)
  exact ⟨γ, _, hγ.symm⟩

/-- **Finite-index subgroups of the cusp stabilisers suffice.** If `T c ≤ Γ_c` has finite index
for every cusp `c` and `A` is torsion-free, a character is cuspidal iff it vanishes on every
`T c`. For instance, for `Γ ≤ GL₂(𝓞_K)` with `K` imaginary quadratic (finite unit group), `T c`
may be taken to be the translation subgroup of `Γ_c`. -/
theorem mem_cuspidalHom_iff_of_relIndex_ne_zero [IsAddTorsionFree A]
    {T : ℙ K (Fin 2 → K) → Subgroup Γ} (hT : ∀ c, T c ≤ stabilizer Γ c)
    (hT' : ∀ c, (T c).relIndex (stabilizer Γ c) ≠ 0) {φ : Additive Γ →+ A} :
    φ ∈ cuspidalHom K Γ R A ↔ ∀ c, ∀ γ ∈ T c, φ (Additive.ofMul γ) = 0 := by
  refine ⟨fun h c γ hγ ↦ h c γ (hT c hγ), fun h c γ hγ ↦ ?_⟩
  obtain ⟨n, hn, -, hγn⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero (hT' c) hγ
  rw [← nsmul_eq_zero_iff_right hn.ne', ← map_nsmul, ← ofMul_pow]
  exact h c _ hγn.1

end Hom

section H1

variable {k : Type u} [CommRing k] {Γ : Subgroup (GL (Fin 2) K)} (A : Rep k Γ) [A.IsTrivial]

/-- The **cuspidal cohomology** `H¹_cusp(Γ, A)` of `Γ ≤ GL₂(K)` with trivial coefficients `A`:
the classes in `H¹(Γ, A)` whose character, under `groupCohomology.H1IsoOfIsTrivial`, vanishes on
every cusp stabiliser. By `cuspidalH1_eq_iInf_ker` this is the intersection of the kernels of the
restrictions to the cusp stabilisers. -/
noncomputable def cuspidalH1 : Submodule k (H1 A) :=
  (cuspidalHom K Γ k A).comap (H1IsoOfIsTrivial A).toLinearEquiv.toLinearMap

variable {K A}

/-- A class is cuspidal iff its character is cuspidal. -/
@[simp]
theorem mem_cuspidalH1_iff {x : H1 A} :
    x ∈ cuspidalH1 K A ↔ (H1IsoOfIsTrivial A).hom x ∈ cuspidalHom K Γ k A :=
  Iff.rfl

/-- A class is cuspidal iff its restriction to the stabiliser of every cusp vanishes. -/
theorem mem_cuspidalH1_iff_forall_map_eq_zero {x : H1 A} :
    x ∈ cuspidalH1 K A ↔
      ∀ c : ℙ K (Fin 2 → K), map (stabilizer Γ c).subtype (𝟙 (Rep.res _ A)) 1 x = 0 := by
  simp only [mem_cuspidalH1_iff, mem_cuspidalHom_iff,
    map₁_eq_zero_iff_of_isTrivial, Subtype.forall, Subgroup.coe_subtype]

variable (K A) in
/-- **`H¹_cusp` is the common kernel of the cusp restrictions**:
`H¹_cusp(Γ, A) = ⋂_c ker (H¹(Γ, A) → H¹(Γ_c, A))`. -/
theorem cuspidalH1_eq_iInf_ker :
    cuspidalH1 K A =
      ⨅ c : ℙ K (Fin 2 → K),
        LinearMap.ker (map (stabilizer Γ c).subtype (𝟙 (Rep.res _ A)) 1).hom := by
  ext x
  simp only [mem_cuspidalH1_iff_forall_map_eq_zero, Submodule.mem_iInf, LinearMap.mem_ker]

/-- A class is cuspidal iff its restriction to the stabiliser of a chosen representative of each
`Γ`-orbit of cusps vanishes. -/
theorem mem_cuspidalH1_iff_forall_out {x : H1 A} :
    x ∈ cuspidalH1 K A ↔
      ∀ c : orbitRel.Quotient Γ (ℙ K (Fin 2 → K)),
        map (stabilizer Γ c.out).subtype (𝟙 (Rep.res _ A)) 1 x = 0 := by
  simp only [mem_cuspidalH1_iff, mem_cuspidalHom_iff_forall_out,
    map₁_eq_zero_iff_of_isTrivial, Subtype.forall, Subgroup.coe_subtype]

/-- For torsion-free coefficients, a class is cuspidal iff its restriction to a finite-index
subgroup `T c` of each cusp stabiliser vanishes. -/
theorem mem_cuspidalH1_iff_of_relIndex_ne_zero [IsAddTorsionFree A]
    {T : ℙ K (Fin 2 → K) → Subgroup Γ} (hT : ∀ c, T c ≤ stabilizer Γ c)
    (hT' : ∀ c, (T c).relIndex (stabilizer Γ c) ≠ 0) {x : H1 A} :
    x ∈ cuspidalH1 K A ↔ ∀ c, map (T c).subtype (𝟙 (Rep.res _ A)) 1 x = 0 := by
  simp only [mem_cuspidalH1_iff, mem_cuspidalHom_iff_of_relIndex_ne_zero hT hT',
    map₁_eq_zero_iff_of_isTrivial, Subtype.forall, Subgroup.coe_subtype]

variable (K A) in
/-- The isomorphism `H¹(Γ, A) ≅ Hom(Γ, A)` restricts to an isomorphism between `H¹_cusp(Γ, A)`
and the cuspidal characters. -/
noncomputable def cuspidalH1Equiv : cuspidalH1 K A ≃ₗ[k] cuspidalHom K Γ k A :=
  (H1IsoOfIsTrivial A).toLinearEquiv.ofSubmodules _ _
    (Submodule.map_comap_eq_of_surjective (H1IsoOfIsTrivial A).toLinearEquiv.surjective _)

/-- `cuspidalH1Equiv` sends a cuspidal class to its character. -/
@[simp]
theorem coe_cuspidalH1Equiv_apply (x : cuspidalH1 K A) :
    (cuspidalH1Equiv K A x : Additive Γ →+ A) = (H1IsoOfIsTrivial A).hom x :=
  (rfl)

/-- The inverse of `cuspidalH1Equiv` sends a cuspidal character to its class in `H¹(Γ, A)`. -/
@[simp]
theorem coe_cuspidalH1Equiv_symm_apply (φ : cuspidalHom K Γ k A) :
    ((cuspidalH1Equiv K A).symm φ : H1 A) = (H1IsoOfIsTrivial A).inv φ :=
  (rfl)

end H1

end TauCeti.Bianchi
