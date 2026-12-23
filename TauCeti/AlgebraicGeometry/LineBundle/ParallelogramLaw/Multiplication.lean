/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ParallelogramLaw
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import TauCeti.AlgebraicGeometry.LineBundle.PairingKernel
public import TauCeti.AlgebraicGeometry.LineBundle.TranslationLift

/-!
# The class relation for pullbacks along multiplication

For line bundles `P` and `M` on a group object `G` over a base with trivial Picard group, whose
classes satisfy the parallelogram law, pullback along the multiplication `[d]` multiplies classes by
`d²`, so `[d]^* P ⊗ M ^ (d²)` and `[d]^* M ⊗ P ^ (d²)` are isomorphic.

## Main results

* `TauCeti.AlgebraicGeometry.LineBundleClass.ParallelogramLaw.pullback_hom`: the parallelogram law
  passes to pullbacks along homomorphisms.
* `TauCeti.AlgebraicGeometry.LineBundleClass.ParallelogramLaw.mem_pairingKernel_pow_of_pow_mem`:
  if `a ^ n` is in the kernel of the pairing of `c`, then `a` is in that of `c ^ n`.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_isSectionLift_leftTranslation_objTensorPow`:
  over a base with trivial Picard group, if the translation by `z ^ m` lifts to `N`, then the
  translation by `z` lifts to `N ^ m`.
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

/-- **The parallelogram law along homomorphisms.** If the class `c` on `G` satisfies the
parallelogram law, so does its pullback along a homomorphism `f : H ⟶ G`. -/
lemma LineBundleClass.ParallelogramLaw.pullback_hom {H : Over S} [GrpObj H] (f : H ⟶ G)
    [IsMonHom f] {c : LineBundleClass G.left} (hc : c.ParallelogramLaw) :
    (LineBundleClass.pullback f.left c).ParallelogramLaw := by
  refine (LineBundleClass.parallelogramLaw_iff _).2 fun T x y ↦ ?_
  simp only [LineBundleClass.pullback_comp, ← Over.comp_left, MonObj.mul_comp, GrpObj.div_comp,
    MonObj.one_comp]
  exact (LineBundleClass.parallelogramLaw_iff c).1 hc T (x ≫ f) (y ≫ f)

/-- **Kernels of the pairing of powers.** For a class `c` with the parallelogram law on a
commutative group object, if `a ^ n` is in the kernel of the pairing of `c`, then `a` is in the
kernel of the pairing of `c ^ n`: `⟨a, ·⟩_{c ^ n} = ⟨a, ·⟩_c ^ n = ⟨a ^ n, ·⟩_c`. -/
lemma LineBundleClass.ParallelogramLaw.mem_pairingKernel_pow_of_pow_mem [IsCommMonObj G]
    {c : LineBundleClass G.left} (hc : c.ParallelogramLaw) {T : Over S} {a : T ⟶ G} (n : ℕ)
    (ha : a ^ n ∈ LineBundleClass.pairingKernel c T) :
    a ∈ LineBundleClass.pairingKernel (c ^ n) T := by
  rw [LineBundleClass.mem_pairingKernel_iff, LineBundleClass.pairing_pow,
    ← hc.pairing_pow_left, ← MonObj.comp_pow]
  exact LineBundleClass.mem_pairingKernel_iff.1 ha

/-- **Translation lifts to tensor powers.** Over a base with trivial Picard group, let the class
of `N` on a commutative group object `G` satisfy the parallelogram law. If the translation by
`z ^ m` lifts to `N`, then the translation by `z` lifts to `N ^ m`: `z ^ m` is in the kernel of the
pairing of `[N]`, so `z` is in that of `[N] ^ m`. -/
theorem InvertibleSheaf.exists_isSectionLift_leftTranslation_objTensorPow [IsCommMonObj G]
    [Subsingleton (LineBundleClass S)] {N : InvertibleSheaf G.left}
    (hN : (LineBundleClass.mk N).ParallelogramLaw) {z : 𝟙_ (Over S) ⟶ G} (m : ℕ)
    {Φ : Γ(N.obj, ⊤) → Γ(N.obj, ⊤)}
    (hΦ : (leftTranslation (z ^ m)).hom.left.IsSectionLift N.obj N.obj Φ) :
    ∃ Ψ : Γ((N.objTensorPow m).obj, ⊤) → Γ((N.objTensorPow m).obj, ⊤),
      (leftTranslation z).hom.left.IsSectionLift (N.objTensorPow m).obj
        (N.objTensorPow m).obj Ψ := by
  have h₀ (w : 𝟙_ (Over S) ⟶ G) (c : LineBundleClass G.left) :
      LineBundleClass.pullback w.left c = LineBundleClass.pullback (1 : 𝟙_ (Over S) ⟶ G).left c :=
    Subsingleton.elim (α := LineBundleClass S) _ _
  have hz := (exists_isSectionLift_leftTranslation_iff (h₀ (z ^ m) _)).1 ⟨Φ, hΦ⟩
  refine (exists_isSectionLift_leftTranslation_iff (h₀ z _)).2 ?_
  rw [LineBundleClass.mk_objTensorPow]
  exact hN.mem_pairingKernel_pow_of_pow_mem m hz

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
  exact LineBundleClass.mk_eq_mk_iff.1 key

end TauCeti.AlgebraicGeometry
