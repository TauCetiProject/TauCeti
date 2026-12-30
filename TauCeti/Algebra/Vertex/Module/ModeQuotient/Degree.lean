/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Module.ModeQuotient.Basic
public import TauCeti.Algebra.Vertex.FieldDegree
public import TauCeti.Algebra.DirectSum.Component

import TauCeti.Algebra.DirectSum.Internal

/-!
# Degrees on the mode quotient

Let `G : ℤ → Submodule R V` be any integer-indexed family of state pieces. The generator
`a(m)` of the derivative quotient `ModeQuotient A` with `a ∈ G p` has degree `p - m - 1`, and
`TauCeti.FormalVertexAxioms.ModeQuotient.degreeSubmodule A G d` is the span of the generators of
degree `d`. These pieces are defined in the quotient for every `G`. When translation maps
`G p` into `G (p + 1)`, the relation `(T a)(m) = -m a(m - 1)` respects this degree.

A weak module whose fields have the same weights for its pieces is acted on by the degree-`d`
piece through maps of degree `d`. When the state pieces form an internal direct sum and translation
raises their degree by one, so do the quotient degree pieces: the degree-`d` projection
`a(m) ↦ (π_{d+m+1} a)(m)` descends through the translation relation. No finiteness, Lie, or
conformal hypothesis is needed.

## Main declarations

* `degreeSubmodule`, `degreeSubmodule_le_iff`, and `generator_mem_degreeSubmodule`: the degree
  pieces and their elimination and introduction rules.
* `iSup_degreeSubmodule`: spanning of the quotient by its degree pieces.
* `isHomogeneous_action`: homogeneity of the action on a compatibly graded weak module.
* `homogeneousComponent_degreeSubmodule_generator`: the homogeneous component of a generator.
* `iSupIndep_degreeSubmodule` and `isInternal_degreeSubmodule`: internality of the grading.

## References

* C. Dong, H. Li, G. Mason, *Vertex operator algebras and associative algebras*, J. Algebra 206
  (1998), arXiv:q-alg/9612010v1, §3, the degree `wt v - m - 1` on the quotient (3.1).
-/

public section
noncomputable section

namespace TauCeti.FormalVertexAxioms.ModeQuotient

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

section Degree

variable (A : FormalVertexAxioms R V) (G : ℤ → Submodule R V)

/-- The degree-`d` piece of the mode quotient, spanned by the generators `a(m)` with
`a ∈ G (d + m + 1)`, that is, of degree `wt a - m - 1 = d`. -/
def degreeSubmodule (d : ℤ) : Submodule R (ModeQuotient A) :=
  ⨆ m : ℤ, (G (d + m + 1)).map (generatorₗ A m)

variable {A G}

/-- A submodule contains the degree-`d` piece exactly when it contains every generator `a(m)`
with `a ∈ G (d + m + 1)`. -/
theorem degreeSubmodule_le_iff {P : Submodule R (ModeQuotient A)} {d : ℤ} :
    degreeSubmodule A G d ≤ P ↔ ∀ (a : V) (m : ℤ), a ∈ G (d + m + 1) → generator A a m ∈ P := by
  simp only [degreeSubmodule, iSup_le_iff, Submodule.map_le_iff_le_comap]
  exact ⟨fun h a m ha ↦ by simpa only [Submodule.mem_comap, generatorₗ_apply] using h m ha,
    fun h m a ha ↦ by simpa only [Submodule.mem_comap, generatorₗ_apply] using h a m ha⟩

/-- The generator `a(m)` with `a ∈ G p` lies in the piece of degree `p - m - 1`. -/
theorem generator_mem_degreeSubmodule {a : V} {p m d : ℤ} (ha : a ∈ G p) (hd : p - m - 1 = d) :
    generator A a m ∈ degreeSubmodule A G d := by
  have hp : d + m + 1 = p := by omega
  exact (degreeSubmodule_le_iff (P := degreeSubmodule A G d)).1 le_rfl a m (by rwa [hp])

/-- If the state pieces span `V`, the degree pieces span the mode quotient. -/
theorem iSup_degreeSubmodule (hG : ⨆ p, G p = ⊤) : ⨆ d, degreeSubmodule A G d = ⊤ := by
  rw [eq_top_iff, ← span_range_generator A, Submodule.span_le, Set.range_subset_iff]
  rintro ⟨a, m⟩
  rw [SetLike.mem_coe]
  have ha : a ∈ ⨆ p, G p := by
    rw [hG]
    exact Submodule.mem_top
  exact Submodule.iSup_induction G
    (motive := fun a ↦ generator A a m ∈ ⨆ d, degreeSubmodule A G d) ha
    (fun p a ha ↦ Submodule.mem_iSup_of_mem (p - m - 1) (generator_mem_degreeSubmodule ha rfl))
    (by simp)
    (fun a b ha hb ↦ by
      rw [generator_add]
      exact Submodule.add_mem _ ha hb)

/-- **Degree of the weak-module action.** If every field of a state of `G p` acts on the weak
module with weight `p` for the pieces `H`, an element of degree `d` acts by a map of degree
`d`. -/
theorem isHomogeneous_action {M : Type*} [AddCommGroup M] [Module R M] (B : A.WeakModule M)
    {H : ℤ → Submodule R M}
    (hB : ∀ {p : ℤ} {a : V}, a ∈ G p → VertexOperator.HasWeight H p (B.field a))
    {x : ModeQuotient A} {d : ℤ} (hx : x ∈ degreeSubmodule A G d) :
    (action A B x).IsHomogeneous H H d := by
  have hle : degreeSubmodule A G d ≤
      (LinearMap.homogeneousSubmodule (S := R) H H d).comap (action A B) :=
    degreeSubmodule_le_iff.2 fun a m ha ↦ by
      rw [Submodule.mem_comap, action_generator, LinearMap.mem_homogeneousSubmodule]
      simpa only [show d + m + 1 - m - 1 = d by ring] using (hB ha).isHomogeneous m
  exact LinearMap.mem_homogeneousSubmodule.1 (Submodule.mem_comap.1 (hle hx))

end Degree

section Components

variable {A : FormalVertexAxioms R V} {G : ℤ → Submodule R V}

/-- The degree-`d` homogeneous component of a generator is obtained by taking the
`(d + m + 1)`-st homogeneous component of its state. -/
@[simp high] -- Prefer the generator formula to the general homogeneous-component formula.
theorem homogeneousComponent_degreeSubmodule_generator
    [DirectSum.Decomposition G] [DirectSum.Decomposition (degreeSubmodule A G)]
    (d m : ℤ) (a : V) :
    homogeneousComponent (degreeSubmodule A G) d (generator A a m) =
      generator A (homogeneousComponent G (d + m + 1) a) m := by
  have hinj : Function.Injective (fun p : ℤ ↦ p - m - 1) := by
    intro p q hpq
    change p - m - 1 = q - m - 1 at hpq
    omega
  rw [homogeneousComponent_apply, homogeneousComponent_apply]
  have h := DirectSum.map_decompose_shift G (degreeSubmodule A G)
    (generatorₗ A m).toAddMonoidHom (fun p ↦ p - m - 1) hinj
    (fun _ _ ha ↦ by
      rw [LinearMap.toAddMonoidHom_coe, generatorₗ_apply]
      exact generator_mem_degreeSubmodule ha rfl)
    (d + m + 1) a
  rw [LinearMap.toAddMonoidHom_coe, generatorₗ_apply, generatorₗ_apply] at h
  have hindex : d + m + 1 - m - 1 = d := by ring
  rw [hindex] at h
  exact h.symm

end Components

section Internal

variable {A : FormalVertexAxioms R V} {G : ℤ → Submodule R V} (hGi : DirectSum.IsInternal G)
  (hT : ∀ {p : ℤ} {a : V}, a ∈ G p → A.translation a ∈ G (p + 1))

section Projection

variable [DirectSum.Decomposition G]

include hT in
/-- The degree-`d` projection of the mode quotient: `a(m) ↦ (π_{d+m+1} a)(m)`. -/
private noncomputable def degreeProj (d : ℤ) : ModeQuotient A →ₗ[R] ModeQuotient A :=
  lift A (fun m ↦ generatorₗ A m ∘ₗ homogeneousComponent G (d + m + 1)) (by
    intro a m
    simp only [LinearMap.comp_apply, generatorₗ_apply]
    have hshift : homogeneousComponent G (d + m + 1) (A.translation a) =
        A.translation (homogeneousComponent G (d + m) a) := by
      rw [homogeneousComponent_apply, homogeneousComponent_apply]
      simpa only [LinearMap.toAddMonoidHom_coe] using
        (DirectSum.map_decompose_shift G G A.translation.toAddMonoidHom (· + 1)
          (add_left_injective 1) (fun _ _ ha ↦ by
            rw [LinearMap.toAddMonoidHom_coe]
            exact hT ha) (d + m) a).symm
    rw [hshift, generator_translation,
      show d + (m - 1) + 1 = d + m by ring, neg_smul, neg_add_cancel])

include hT in
private theorem degreeProj_generator (d m : ℤ) (a : V) :
    degreeProj (G := G) hT d (generator A a m) =
      generator A (homogeneousComponent G (d + m + 1) a) m := by
  simp [degreeProj]

include hT in
private theorem degreeProj_of_mem_self {d : ℤ} {x : ModeQuotient A}
    (hx : x ∈ degreeSubmodule A G d) : degreeProj (G := G) hT d x = x := by
  have hle : degreeSubmodule A G d ≤ LinearMap.ker (degreeProj (G := G) hT d - LinearMap.id) :=
    degreeSubmodule_le_iff.2 fun a m ha ↦ by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, degreeProj_generator (G := G),
        homogeneousComponent_apply_of_mem G ha, LinearMap.id_apply, sub_self]
  simpa [sub_eq_zero] using hle hx

include hT in
private theorem degreeProj_of_mem_ne {d e : ℤ} {x : ModeQuotient A}
    (hx : x ∈ degreeSubmodule A G e) (hed : e ≠ d) : degreeProj (G := G) hT d x = 0 := by
  have hle : degreeSubmodule A G e ≤ LinearMap.ker (degreeProj (G := G) hT d) :=
    degreeSubmodule_le_iff.2 fun a m ha ↦ by
      rw [LinearMap.mem_ker, degreeProj_generator (G := G),
        homogeneousComponent_apply_of_mem_ne G ha (by omega), generator_zero]
  exact hle hx

end Projection

include hGi hT in
/-- **The degree pieces are independent**, when the state pieces form an internal direct sum
and translation raises their degree by one. -/
theorem iSupIndep_degreeSubmodule : iSupIndep (degreeSubmodule A G) := by
  let := hGi.chooseDecomposition
  intro d
  rw [Submodule.disjoint_def]
  intro x hx hx'
  have hker : (⨆ e, ⨆ (_ : e ≠ d), degreeSubmodule A G e) ≤
      LinearMap.ker (degreeProj (G := G) hT d) :=
    iSup₂_le fun e he y hy ↦ LinearMap.mem_ker.2 (degreeProj_of_mem_ne (G := G) hT hy he)
  rw [← degreeProj_of_mem_self (G := G) hT hx]
  exact hker hx'

include hGi hT in
/-- **The degree grading of the mode quotient** is an internal direct sum, when the state
pieces form an internal direct sum and translation raises their degree by one. -/
theorem isInternal_degreeSubmodule : DirectSum.IsInternal (degreeSubmodule A G) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_degreeSubmodule hGi hT) (iSup_degreeSubmodule hGi.submodule_iSup_eq_top)

end Internal

end TauCeti.FormalVertexAxioms.ModeQuotient
