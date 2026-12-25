/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Jacquet.Basic
import TauCeti.RepresentationTheory.Coinvariants

/-!
# Examples of Jacquet modules

* If `P` acts trivially on `V`, the projection `V ⟶ V_N` is bijective and `M` acts trivially on
  `V_N`. For a Borel subgroup of `GL₂(ℚ_p)` and the trivial representation, the unnormalised
  Jacquet module is the trivial character of the torus.
* For a discrete group `G` with its regular representation `A[G]` and `N = G`, the Jacquet module
  is `A`, and every basis vector maps to `1`.
-/

public section

open CategoryTheory Representation
open scoped MonoidAlgebra

namespace TauCeti.SmoothRep

universe w u v v'

variable {A : Type u} [CommRing A] {P : Type v} [Group P] [TopologicalSpace P]
  [SeparatelyContinuousMul P] {M : Type v'} [Group M] [TopologicalSpace M] (N : Subgroup P)
  [N.Normal] (φ : M →ₜ* P)

/-- The Jacquet module of a trivial representation is that representation. -/
example (V : SmoothRep.{w} A P) [V.obj.ρ.IsTrivial] :
    Function.Bijective (jacquetMk A N φ V).hom.hom := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv ↦ ?_, jacquetMk_surjective N φ V⟩
  have : IsTrivial (V.obj.ρ.comp N.subtype) := ⟨fun n ↦ IsTrivial.out (ρ := V.obj.ρ) n⟩
  have h : Coinvariants.ker (V.obj.ρ.comp N.subtype) = ⊥ := coinvariantsKer_eq_bot
  exact (Submodule.mem_bot A).1 (h.le ((jacquetMk_eq_zero_iff N φ V v).1 hv))

/-- The Levi factor acts trivially on the Jacquet module of a trivial representation. -/
example (V : SmoothRep.{w} A P) [V.obj.ρ.IsTrivial] (m : M)
    (x : ((jacquetFunctor A N φ).obj V).obj) :
    ((jacquetFunctor A N φ).obj V).obj.ρ m x = x := by
  obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective (V.obj.ρ.comp N.subtype) x
  rw [jacquetFunctor_obj_obj_ρ_apply_mk, isTrivial_apply]

/-- For the regular representation of a discrete group `G` and `N = G`, the Jacquet module is `A`:
there is an isomorphism which sends the class of every basis vector to `1`. -/
example (G : Type v) [Group G] [TopologicalSpace G] [DiscreteTopology G] (ψ : M →ₜ* G) :
    let V : SmoothRep.{max u v} A G := of (leftRegular A G)
    ∃ e : ((jacquetFunctor A (⊤ : Subgroup G) ψ).obj V).obj ≃ₗ[A] A,
      ∀ g : G, e ((jacquetMk A ⊤ ψ V).hom.hom (MonoidAlgebra.single g 1)) = 1 := by
  intro V
  let s : A[G] →ₗ[A] A := (MonoidAlgebra.lift A A G 1).toLinearMap
  have hs (g : G) : s (MonoidAlgebra.single g 1) = 1 := by simp [s]
  refine ⟨LinearEquiv.ofLinearMap
    (Coinvariants.lift ((leftRegular A G).comp (⊤ : Subgroup G).subtype) s fun g ↦ ?_)
    (LinearMap.toSpanSingleton A _ (Coinvariants.mk _ (MonoidAlgebra.single 1 1))) ?_ ?_,
    fun g ↦ (congrArg _ (jacquetMk_hom_hom_apply ⊤ ψ V _)).trans (hs g)⟩
  · ext x
    simp [s]
  · exact LinearMap.ext_ring ((congrArg _ (LinearMap.toSpanSingleton_apply_one ..)).trans (hs 1))
  · refine Coinvariants.hom_ext (MonoidAlgebra.lhom_ext' fun x ↦ LinearMap.ext_ring ?_)
    -- The class of `x` is that of `x * 1`, so it is the class of `1`.
    have h : Coinvariants.mk ((leftRegular A G).comp (⊤ : Subgroup G).subtype)
        (MonoidAlgebra.single x 1) = Coinvariants.mk _ (MonoidAlgebra.single 1 1) := by
      simpa [Subgroup.smul_def] using Coinvariants.mk_self_apply
        ((leftRegular A G).comp (⊤ : Subgroup G).subtype) ⟨x, trivial⟩ (MonoidAlgebra.single 1 1)
    exact ((congrArg (· • Coinvariants.mk _ (MonoidAlgebra.single 1 1)) (hs x)).trans
      (one_smul A _)).trans h.symm

end TauCeti.SmoothRep
