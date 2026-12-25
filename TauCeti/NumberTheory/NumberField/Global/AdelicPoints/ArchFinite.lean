/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Basic
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Discrete

/-!
# Rational points in the coordinates for automorphic forms

To differentiate an automorphic form in each infinite variable it is convenient to
write an adelic point as a family of points over the infinite completions together
with one finite adelic point. The rational subgroup in these coordinates uses the
_same_ rational point in all components. Invariance under this subgroup is equivalent
to invariance of the pullback under left translation by the rational diagonal.

We use the convention of `TauCeti.AdelicPoints` for general Dedekind domains.
The closedness and discreteness statements concern the full adeles of a number field.
-/

public noncomputable section

open IsDedekindDomain NumberField WithConv
open scoped NumberField

namespace TauCeti.AdelicPoints

open PointTopology

variable (R K H : Type*) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

section Bialgebra

variable [Semiring H] [Bialgebra K H]

/-- Points over the completion at the infinite place `w`. -/
abbrev InfiniteLocalPoints (w : InfinitePlace K) := WithConv (H →ₐ[K] w.Completion)

/-- Split off the coordinates at infinity, keeping the finite component adelic. -/
def archFiniteEquiv :
    AdelicPoints R K H ≃ₜ* (∀ w, InfiniteLocalPoints K H w) × FiniteAdelicPoints R K H :=
  piProdContinuousMulEquiv K H (fun w : InfinitePlace K ↦ w.Completion) (FiniteAdeleRing R K)

variable {R K H}

@[simp]
theorem archFiniteEquiv_fst (x : AdelicPoints R K H) (w : InfinitePlace K) :
    (archFiniteEquiv R K H x).1 w = infinitePlaceProjection R K H w x := by
  apply WithConv.ext
  apply AlgHom.ext
  intro h
  rw [archFiniteEquiv, piProdContinuousMulEquiv_apply_fst, infinitePlaceProjection_apply_apply]

@[simp]
theorem archFiniteEquiv_snd (x : AdelicPoints R K H) :
    (archFiniteEquiv R K H x).2 = finiteProjection R K H x := by
  apply WithConv.ext
  apply AlgHom.ext
  intro h
  rw [archFiniteEquiv, piProdContinuousMulEquiv_apply_snd, finiteProjection_apply_apply]

@[simp]
theorem infinitePlaceProjection_archFiniteEquiv_symm
    (g : (∀ w, InfiniteLocalPoints K H w) × FiniteAdelicPoints R K H) (w : InfinitePlace K) :
    infinitePlaceProjection R K H w ((archFiniteEquiv R K H).symm g) = g.1 w := by
  rw [← archFiniteEquiv_fst, ContinuousMulEquiv.apply_symm_apply]

@[simp]
theorem finiteProjection_archFiniteEquiv_symm
    (g : (∀ w, InfiniteLocalPoints K H w) × FiniteAdelicPoints R K H) :
    finiteProjection R K H ((archFiniteEquiv R K H).symm g) = g.2 := by
  rw [← archFiniteEquiv_snd, ContinuousMulEquiv.apply_symm_apply]

end Bialgebra

section HopfAlgebra

variable [Semiring H] [HopfAlgebra K H]

/-- The rational diagonal as a subgroup of the product acting by left translation. -/
def rationalSubgroup :
    Subgroup ((∀ w, InfiniteLocalPoints K H w) × FiniteAdelicPoints R K H) :=
  ((archFiniteEquiv R K H).toMonoidHom.comp (diagonal R K H)).range

theorem coe_rationalSubgroup :
    (rationalSubgroup R K H : Set _) = (archFiniteEquiv R K H) '' Set.range (diagonal R K H) := by
  rw [rationalSubgroup, MonoidHom.coe_range, MonoidHom.coe_comp, Set.range_comp]
  rfl

variable {R K H}

/-- The archimedean and finite components come from one rational point. -/
theorem mem_rationalSubgroup_iff
    {g : (∀ w, InfiniteLocalPoints K H w) × FiniteAdelicPoints R K H} :
    g ∈ rationalSubgroup R K H ↔ ∃ x : WithConv (H →ₐ[K] K),
      (∀ w, AlgHom.mapValue (Algebra.ofId K w.Completion) x = g.1 w) ∧
      finiteDiagonal R K H x = g.2 := by
  rw [rationalSubgroup, MonoidHom.mem_range]
  refine exists_congr fun x ↦ ?_
  change archFiniteEquiv R K H (diagonal R K H x) = g ↔ _
  simp [Prod.ext_iff, funext_iff]

/-- Left invariance in product coordinates agrees with rational left invariance on
the adelic group. -/
theorem leftInvariant_rationalSubgroup_iff {X : Type*}
    (f : (∀ w, InfiniteLocalPoints K H w) × FiniteAdelicPoints R K H → X) :
    (∀ γ ∈ rationalSubgroup R K H, ∀ g, f (γ * g) = f g) ↔
      ∀ x : WithConv (H →ₐ[K] K), ∀ y : AdelicPoints R K H,
        f (archFiniteEquiv R K H (diagonal R K H x * y)) = f (archFiniteEquiv R K H y) := by
  constructor
  · intro h x y
    rw [map_mul]
    exact h _ ⟨x, rfl⟩ _
  · rintro h γ ⟨x, rfl⟩ g
    obtain ⟨y, rfl⟩ := (archFiniteEquiv R K H).surjective g
    have hxy := h x y
    rw [map_mul] at hxy
    exact hxy

end HopfAlgebra

variable [NumberField K]

/-- The rational subgroup in product coordinates is closed. -/
theorem isClosed_rationalSubgroup [Semiring H] [HopfAlgebra K H] :
    IsClosed (SetLike.coe (rationalSubgroup (𝓞 K) K H)) := by
  rw [coe_rationalSubgroup]
  exact (archFiniteEquiv (𝓞 K) K H).toHomeomorph.isClosedMap _ (isClosed_range_diagonal K H)

/-- For a group of finite type the rational subgroup is discrete. -/
instance [CommSemiring H] [HopfAlgebra K H] [Algebra.FiniteType K H] :
    DiscreteTopology (rationalSubgroup (𝓞 K) K H) := by
  rw [← SetLike.isDiscrete_iff_discreteTopology, coe_rationalSubgroup]
  exact (isDiscrete_range_diagonal K H).image
    (archFiniteEquiv (𝓞 K) K H).toHomeomorph.isInducing

end TauCeti.AdelicPoints
