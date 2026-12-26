/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ParallelogramLaw
public import TauCeti.AlgebraicGeometry.LineBundle.TranslationLift

/-!
# The class relation for pullbacks along multiplication

For line bundles `P` and `M` on a group object `G` over a base with trivial Picard group, whose
classes satisfy the parallelogram law, pullback along the multiplication `[d]` multiplies classes by
`d²`, so `[d]^* P ⊗ M ^ (d²)` and `[d]^* M ⊗ P ^ (d²)` are isomorphic.

## Main results

* `TauCeti.AlgebraicGeometry.LineBundleClass.ParallelogramLaw.zpow_mem_pairingKernel_iff`: for a
  class `c` satisfying the parallelogram law on a commutative group object, `a ^ n` is in the kernel
  of the pairing of `c` exactly when `a` is in that of `c ^ n`.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_isSectionLift_leftTranslation_objTensorPow_iff`:
  over a base with trivial Picard group, for a line bundle `N` whose class satisfies the
  parallelogram law on a commutative group object, the translation by `z ^ m` lifts to `N` exactly
  when the translation by `z` lifts to `N ^ m`.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.nonempty_iso_pullback_pow_tensorObj`:
  `[d]^* P ⊗ M ^ (d²) ≅ [d]^* M ⊗ P ^ (d²)`.

## References

* Compare `New.Variety.picClass_pull_nsmul_mul_pow_eq` in `src/Lib/Shimura/ArcExtension.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`
  (Apache 2.0).
-/

public section

open CategoryTheory MonoidalCategory

open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

variable {S : Scheme.{u}} {G : Over S} [GrpObj G]

/-- **Kernels of the pairing of powers.** For a class `c` with the parallelogram law on a
commutative group object, `a ^ n` is in the kernel of the pairing of `c` exactly when `a` is in the
kernel of the pairing of `c ^ n`: `⟨a, ·⟩_{c ^ n} = ⟨a, ·⟩_c ^ n = ⟨a ^ n, ·⟩_c`. -/
lemma LineBundleClass.ParallelogramLaw.zpow_mem_pairingKernel_iff [IsCommMonObj G]
    {c : LineBundleClass G.left} (hc : c.ParallelogramLaw) {T : Over S} (a : T ⟶ G) (n : ℤ) :
    a ^ n ∈ LineBundleClass.pairingKernel c T ↔ a ∈ LineBundleClass.pairingKernel (c ^ n) T := by
  rw [LineBundleClass.mem_pairingKernel_iff, LineBundleClass.mem_pairingKernel_iff,
    GrpObj.comp_zpow, hc.pairing_zpow_left, LineBundleClass.pairing_zpow]

/-- **Translation lifts to tensor powers.** Over a base with trivial Picard group, let the class
of `N` on a commutative group object `G` satisfy the parallelogram law. The translation by `z ^ m`
lifts to `N` exactly when the translation by `z` lifts to `N ^ m`: `z ^ m` is in the kernel of the
pairing of `[N]` exactly when `z` is in that of `[N] ^ m`. -/
theorem InvertibleSheaf.exists_isSectionLift_leftTranslation_objTensorPow_iff [IsCommMonObj G]
    [Subsingleton (LineBundleClass S)] {N : InvertibleSheaf G.left}
    (hN : (LineBundleClass.mk N).ParallelogramLaw) (z : 𝟙_ (Over S) ⟶ G) (m : ℕ) :
    (∃ Φ : Γ(N.obj, ⊤) → Γ(N.obj, ⊤),
      (leftTranslation (z ^ m)).hom.left.IsSectionLift N.obj N.obj Φ) ↔
    ∃ Ψ : Γ((N.objTensorPow m).obj, ⊤) → Γ((N.objTensorPow m).obj, ⊤),
      (leftTranslation z).hom.left.IsSectionLift (N.objTensorPow m).obj
        (N.objTensorPow m).obj Ψ := by
  -- the scheme underlying the unit object `𝟙_ (Over S)` is by definition `S`
  have h₀ (w : 𝟙_ (Over S) ⟶ G) (c : LineBundleClass G.left) :
      LineBundleClass.pullback w.left c = LineBundleClass.pullback (1 : 𝟙_ (Over S) ⟶ G).left c :=
    Subsingleton.elim (α := LineBundleClass S) _ _
  rw [exists_isSectionLift_leftTranslation_iff (h₀ (z ^ m) _),
    exists_isSectionLift_leftTranslation_iff (h₀ z _), LineBundleClass.mk_objTensorPow]
  simpa only [zpow_natCast] using hN.zpow_mem_pairingKernel_iff z m

/-- **The class relation along multiplication by `d`.** Over a base with trivial Picard group, for
line bundles `P` and `M` on `G` whose classes satisfy the parallelogram law,
`[d]^* P ⊗ M ^ (d²)` and `[d]^* M ⊗ P ^ (d²)` are isomorphic: both have class `(P ⊗ M) ^ (d²)`. -/
theorem InvertibleSheaf.nonempty_iso_pullback_pow_tensorObj [Subsingleton (LineBundleClass S)]
    (P M : InvertibleSheaf G.left) (hP : (LineBundleClass.mk P).ParallelogramLaw)
    (hM : (LineBundleClass.mk M).ParallelogramLaw) (d : ℕ) :
    Nonempty ((Scheme.Modules.pullback (𝟙 G ^ d).left).obj P.obj ⊗ TauCeti.tensorPow M.obj (d ^ 2) ≅
      (Scheme.Modules.pullback (𝟙 G ^ d).left).obj M.obj ⊗ TauCeti.tensorPow P.obj (d ^ 2)) := by
  have key : LineBundleClass.mk ((InvertibleSheaf.pullback (𝟙 G ^ d).left).obj P ⊗
      M.objTensorPow (d ^ 2)) =
        LineBundleClass.mk ((InvertibleSheaf.pullback (𝟙 G ^ d).left).obj M ⊗
          P.objTensorPow (d ^ 2)) := by
    rw [LineBundleClass.mk_tensorObj, LineBundleClass.mk_tensorObj,
      LineBundleClass.mk_objTensorPow, LineBundleClass.mk_objTensorPow,
      ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
      hP.pullback_pow_id_of_subsingleton, hM.pullback_pow_id_of_subsingleton, mul_comm]
  simpa only [LineBundleClass.mk_eq_mk_iff, ObjectProperty.tensorObj_obj,
    InvertibleSheaf.pullback_obj_obj, InvertibleSheaf.objTensorPow_obj] using key

end TauCeti.AlgebraicGeometry
