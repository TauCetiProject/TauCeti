/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.DualNumber
public import TauCeti.Algebra.Homology.BalancedTor.LongExact
public import TauCeti.RingTheory.Flat.Balanced.Tor

/-!
# Tests: `Tor` over the dual numbers

Over the dual numbers `k[ε] = k[x] ⧸ (x²)` of a commutative ring `k`, let `k` be a left and a
right `k[ε]`-module through `fst : k[ε] → k`, so that `ε` acts by zero
(`TauCeti.DualNumber.moduleLeft`, `TauCeti.DualNumber.moduleRight`). Then
`Tor_n^{k[ε]}(k, k) ≅ k` as abelian groups in every degree `n`, whatever the ground ring `R` over
which `Tor` is formed (`TauCeti.DualNumber.nonempty_balancedTorAddEquiv`). In particular, when `k`
is nontrivial, `Tor` over `k[ε]` does not vanish in any degree, and `k` is not a flat
`k[ε]`-module (`TauCeti.DualNumber.not_balancedFlat`).

The computation uses the short exact sequence `0 → k → k[ε] → k → 0` of left modules, whose first
map is `x ↦ x ε` and whose second map is `fst`. Since `k[ε]` is projective, the connecting maps of
the long exact sequence of `Tor` give `Tor_{n+1}(k, k) ≅ Tor_n(k, k)` for `n ≥ 1`
(`CategoryTheory.ShortComplex.ShortExact.nonempty_balancedTorSuccAddEquiv`). The same holds for
`n = 0`, because `k ⊗ (x ↦ x ε)` is zero: `y ⊗ x ε = y ε ⊗ x = 0`. Finally
`Tor_0(k, k) = k ⊗_{k[ε]} k ≅ k`. This is the periodic resolution
`⋯ → k[ε] → k[ε] → k[ε] → k` whose maps are all multiplication by `ε`, used one step at a time.

## References

* C. A. Weibel, *An introduction to homological algebra*, Cambridge Stud. Adv. Math. 38,
  Cambridge University Press, 1994, Calculation 3.1.6, p. 67, for the same computation over
  `ℤ ⧸ m` with a periodic free resolution.
-/

public section

noncomputable section

open CategoryTheory Limits MulOpposite TrivSqZeroExt
open TauCeti.BalancedTensorProduct
open scoped DualNumber

universe u

namespace TauCeti.DualNumber

variable (k : Type u) [CommRing k]

/-- `k` is a left `k[ε]`-module through `fst : k[ε] → k`, so that `ε` acts by zero. -/
@[instance_reducible]
def moduleLeft : Module k[ε] k :=
  Module.compHom k (fstHom k k k).toRingHom

/-- `k` is a right `k[ε]`-module through `fst : k[ε] → k`, so that `ε` acts by zero. -/
@[instance_reducible]
def moduleRight : Module k[ε]ᵐᵒᵖ k :=
  Module.compHom k ((fstHom k k k).toRingHom.comp (RingEquiv.toOpposite k[ε]).symm.toRingHom)

attribute [local instance] moduleLeft moduleRight

/-- `b ∈ k[ε]` acts on the left module `k` by multiplication by `fst b`. -/
@[simp]
theorem moduleLeft_smul (b : k[ε]) (x : k) : b • x = fst b * x :=
  (rfl)

/-- `b ∈ k[ε]ᵐᵒᵖ` acts on the right module `k` by multiplication by `fst (unop b)`. -/
@[simp]
theorem moduleRight_smul (b : k[ε]ᵐᵒᵖ) (x : k) : b • x = fst (unop b) * x :=
  (rfl)

/-- Multiplication by `ε`, `x ↦ x ε = inr x`, from `k` onto the ideal `ε k[ε]`. -/
private def epsLinearMap : k →ₗ[k[ε]] k[ε] where
  toFun := inr
  map_add' := inr_add k
  map_smul' b x := by
    rw [moduleLeft_smul]
    ext <;> simp

@[simp]
private theorem epsLinearMap_apply (x : k) : epsLinearMap k x = inr x :=
  (rfl)

/-- The projection `fst : k[ε] → k`, killing `ε`. -/
private def fstLinearMap : k[ε] →ₗ[k[ε]] k where
  toFun := fst
  map_add' := fst_add
  map_smul' := fst_mul

/-- The short exact sequence `0 → k → k[ε] → k → 0` of left `k[ε]`-modules. -/
private def shortComplex : ShortComplex (ModuleCat.{u} k[ε]) :=
  ShortComplex.moduleCatMk (epsLinearMap k) (fstLinearMap k) (LinearMap.ext (fst_inr k))

private theorem shortComplex_shortExact : (shortComplex k).ShortExact where
  exact := (ShortComplex.moduleCat_exact_iff _).2 fun b hb ↦
    ⟨snd b, ext (fst_inr k _ |>.trans hb.symm) rfl⟩
  mono_f := (ModuleCat.mono_iff_injective _).2 inr_injective
  epi_g := (ModuleCat.epi_iff_surjective _).2 fun x ↦ ⟨inl x, fst_inl k x⟩

/-- `k ⊗_{k[ε]} k ≃+ k`, `x ⊗ y ↦ x y`, for the tensor product formed over `ℤ`. -/
private def intTensorAddEquiv : BalancedTensorProduct ℤ k[ε] k k ≃+ k :=
  (LinearEquiv.ofLinearMap
    (lift (LinearMap.mul ℤ k) fun a x y ↦ by
      rw [LinearMap.mul_apply', LinearMap.mul_apply', moduleRight_smul, moduleLeft_smul, unop_op,
        mul_left_comm, mul_assoc])
    (mk ℤ k[ε] (1 : k))
    (LinearMap.ext fun y ↦ by simp)
    (hom_ext fun x y ↦ by
      -- `x ⊗ y = (1 · x) ⊗ y = 1 ⊗ (x y)`, moving `inl x` across the tensor.
      have h : x = op (inl x : k[ε]) • (1 : k) := by simp [moduleRight_smul]
      simp only [LinearMap.coe_comp, Function.comp_apply, lift_tmul, LinearMap.mul_apply',
        mk_apply, LinearMap.id_apply]
      rw [h, balance, moduleLeft_smul, fst_inl, moduleRight_smul, unop_op, fst_inl,
        mul_one])).toAddEquiv

variable (R : Type*) [CommRing R] [Algebra R k[ε]]

/-- `k ⊗ (x ↦ x ε) : k ⊗_{k[ε]} k → k ⊗_{k[ε]} k[ε]` is zero, as `y ⊗ x ε = y ε ⊗ x = 0`. -/
private theorem tensorHom_epsLinearMap :
    tensorHom R (𝟙 (ModuleCat.of k[ε]ᵐᵒᵖ k)) (ModuleCat.ofHom (epsLinearMap k)) = 0 := by
  refine tensorObj_hom_ext R fun x y ↦ ?_
  have h : ModuleCat.ofHom (epsLinearMap k) y = (ε : k[ε]) • (inl y : k[ε]) :=
    TrivSqZeroExt.ext (by simp) (by simp)
  rw [tensorHom_tmul, ModuleCat.id_apply, h, ← balance, moduleRight_smul, unop_op,
    DualNumber.fst_eps, zero_mul, zero_tmul]
  rfl

/-- `Tor_0(k, -)` kills the first map `x ↦ x ε` of the short exact sequence. -/
private theorem balancedTor_zero_map_f :
    ((BalancedTor.{u} R k[ε] 0).obj (.of k[ε]ᵐᵒᵖ k)).map (shortComplex k).f = 0 := by
  rw [← cancel_mono (((fromBalancedTorZero.{u} R k[ε]).app (.of k[ε]ᵐᵒᵖ k)).app _),
    NatTrans.naturality, zero_comp, BalancedTensorProduct.functor_obj_map]
  exact (congrArg (_ ≫ ·) (tensorHom_epsLinearMap k R)).trans comp_zero

/-- `Tor_0(k, k) = k ⊗_{k[ε]} k ≅ k`. -/
private theorem nonempty_balancedTorZeroAddEquiv :
    Nonempty ((((BalancedTor.{u} R k[ε] 0).obj (.of k[ε]ᵐᵒᵖ k)).obj (.of k[ε] k)) ≃+ k) :=
  ⟨(((forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).mapIso
      (asIso (((fromBalancedTorZero.{u} R k[ε]).app (.of k[ε]ᵐᵒᵖ k)).app (.of k[ε] k)))) ≪≫
    tensorObjForgetIntIso R (.of k[ε]ᵐᵒᵖ k) (.of k[ε] k)).addCommGroupIsoToAddEquiv.trans
      (intTensorAddEquiv k)⟩

/-- **`Tor` over the dual numbers.** For the left and right `k[ε]`-module `k`, on which `ε` acts
by zero, `Tor_n^{k[ε]}(k, k)` is isomorphic to `k` as an abelian group in every degree `n`, for
`Tor` formed over any ground ring `R`. -/
theorem nonempty_balancedTorAddEquiv (n : ℕ) :
    Nonempty ((((BalancedTor.{u} R k[ε] n).obj (.of k[ε]ᵐᵒᵖ k)).obj (.of k[ε] k)) ≃+ k) := by
  induction n with
  | zero => exact nonempty_balancedTorZeroAddEquiv k R
  | succ n ih =>
    obtain ⟨e⟩ := ih
    -- The middle term `k[ε]` of the short exact sequence is projective.
    have h₂ : IsZero (((BalancedTor.{u} R k[ε] (n + 1)).obj (.of k[ε]ᵐᵒᵖ k)).obj
        (shortComplex k).X₂) :=
      isZero_balancedTor_succ_of_projective R k[ε] _ (ModuleCat.of k[ε] k[ε]) n
    have hf : ((BalancedTor.{u} R k[ε] n).obj (.of k[ε]ᵐᵒᵖ k)).map (shortComplex k).f = 0 := by
      cases n with
      | zero => exact balancedTor_zero_map_f k R
      | succ m =>
        exact (isZero_balancedTor_succ_of_projective R k[ε] _ (ModuleCat.of k[ε] k[ε])
          m).eq_of_tgt _ _
    obtain ⟨e'⟩ := (shortComplex_shortExact k).nonempty_balancedTorSuccAddEquiv
      (.of k[ε]ᵐᵒᵖ k) n h₂ hf
    exact ⟨e'.trans e⟩

/-- Over a nontrivial commutative ring `k`, the `k[ε]`-module `k`, on which `ε` acts by zero, is
not flat: `Tor_1^{k[ε]}(k, k) ≅ k` does not vanish. -/
theorem not_balancedFlat [Nontrivial k] : ¬ Module.BalancedFlat k[ε] k := fun _ ↦ by
  obtain ⟨e⟩ := nonempty_balancedTorAddEquiv k ℤ 1
  have := (ModuleCat.isZero_iff_subsingleton.1
    (Module.BalancedFlat.isZero_balancedTor_succ (M := k) ℤ 0 (.of k[ε]ᵐᵒᵖ k)))
  exact not_subsingleton k e.symm.injective.subsingleton

end TauCeti.DualNumber
