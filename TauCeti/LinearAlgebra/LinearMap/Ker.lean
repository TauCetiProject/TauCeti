/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Algebra.NoZeroSMulDivisors.Defs
import Mathlib.Algebra.GroupWithZero.Action.Units
import Mathlib.Algebra.Module.Congruence.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Kernels of semilinear maps

For semilinear maps over semirings, `LinearMap.sub_mem_ker_iff_eq` detects equality of images
by membership of a difference in the kernel. Only the source needs additive inverses. If the range
of `f` meets the kernel of `g` trivially, then `g ∘ f` has the kernel of `f`
(`LinearMap.ker_comp_eq_ker_of_disjoint`).

Two commuting squares of linear maps whose horizontal sides are linear isomorphisms and which
share a vertical side paste to a commuting square. In a commuting square `f' ∘ d = e ∘ f` with
semilinear horizontal maps, `f` sends the kernel of `d` into the kernel of `e`; with `f' = f`,
this is how a chain map acts on cycles. If moreover `e ∘ e' = 0` and `f'` is injective, then
`e' c = f a` forces `d a = 0`. In a commuting square `g ∘ e₁ = e₂ ∘ f` whose source side `e₁`
is surjective and whose target side `e₂` is injective, `e₁` carries the kernel of `f` onto the
kernel of `g`. The restriction of an injective linear map to submodules is injective. If a linear
form `φ` takes the value `1` at `w`, the projection `z ↦ φ z • w` has the same kernel as `φ`.
The kernels of finitely many nonzero semilinear maps are finitely many proper submodules covering
every point at which one of the maps vanishes. Scaling a semilinear map by a unit preserves its
kernel (`LinearMap.ker_units_smul`), as does scaling by a nonzero element when the scalar action
on the codomain has no zero divisors (`LinearMap.ker_smul_of_ne_zero`).

For linear maps `g : M →ₗ[R] N` and `h : M →ₗ[R] N'` over a semiring `R` with equal kernels, if
`g` is surjective and its codomain `N` is an additive group, then `g` and `h` identify the same
pairs of elements of `M` (`LinearMap.apply_eq_iff_of_ker_eq`). If moreover `h` is surjective, the
two maps identify their codomains (`LinearMap.equivOfSurjectiveOfKerEq`).

If `s ∘ i = id` and `i ∘ s = id - q`, then `i` identifies its source with the kernel of `q`
(`LinearMap.equivKerOfCompEqIdSub`), with inverse the restriction of `s`.

An invertible change of coordinates does not change a common kernel: if `a * d - b * c` is a unit,
then `a • f + b • g` and `c • f + d • g` have the same common kernel as `f` and `g`
(`LinearMap.ker_smul_add_smul_inf_ker_smul_add_smul`).
-/

public section

namespace LinearMap

/-- Two vectors have the same image exactly when their difference lies in the kernel.
This extends `LinearMap.sub_mem_ker_iff` to semirings and targets without additive inverses. -/
theorem sub_mem_ker_iff_eq {R S M N : Type*} [Semiring R] [Semiring S]
    [AddCommGroup M] [Module R M] [AddCommMonoid N] [Module S N] {σ : R →+* S}
    (f : M →ₛₗ[σ] N) {x y : M} : x - y ∈ ker f ↔ f x = f y := by
  rw [mem_ker]
  simpa only [AddMonoidHom.mem_ker, toAddMonoidHom_coe] using
    f.toAddMonoidHom.sub_mem_ker_iff (x := x) (y := y)

/-- If the range of `f` meets the kernel of `g` trivially, then `g ∘ f` has the kernel of `f`. -/
theorem ker_comp_eq_ker_of_disjoint {R₁ R₂ R₃ N₁ N₂ N₃ : Type*} [Semiring R₁] [Semiring R₂]
    [Semiring R₃] [AddCommMonoid N₁] [Module R₁ N₁] [AddCommMonoid N₂] [Module R₂ N₂]
    [AddCommMonoid N₃] [Module R₃ N₃] {σ₁₂ : R₁ →+* R₂} [RingHomSurjective σ₁₂] {σ₂₃ : R₂ →+* R₃}
    {σ₁₃ : R₁ →+* R₃} [RingHomCompTriple σ₁₂ σ₂₃ σ₁₃] {f : N₁ →ₛₗ[σ₁₂] N₂} {g : N₂ →ₛₗ[σ₂₃] N₃}
    (h : Disjoint (range f) (ker g)) :
    ker (g.comp f : N₁ →ₛₗ[σ₁₃] N₃) = ker f :=
  le_antisymm (fun v hv ↦ Submodule.disjoint_def.1 h (f v) ⟨v, rfl⟩ hv) (ker_le_ker_comp f g)

variable {R : Type*} [Semiring R] {M N M' N' : Type*} [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid M'] [Module R M'] [AddCommMonoid N'] [Module R N']

/-- Pasting the commuting squares `g ∘ e₁ = e₂ ∘ f` and `k ∘ e₁' = e₂' ∘ g` gives the commuting
square `k ∘ (e₁' ∘ e₁) = (e₂' ∘ e₂) ∘ f`. -/
theorem comp_trans_eq_of_comp_eq {M'' N'' : Type*} [AddCommMonoid M''] [Module R M'']
    [AddCommMonoid N''] [Module R N''] {f : M →ₗ[R] N} {g : M' →ₗ[R] N'} {k : M'' →ₗ[R] N''}
    {e₁ : M ≃ₗ[R] M'} {e₂ : N ≃ₗ[R] N'} {e₁' : M' ≃ₗ[R] M''} {e₂' : N' ≃ₗ[R] N''}
    (h : g ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ f)
    (h' : k ∘ₗ e₁'.toLinearMap = e₂'.toLinearMap ∘ₗ g) :
    k ∘ₗ (e₁.trans e₁').toLinearMap = (e₂.trans e₂').toLinearMap ∘ₗ f := by
  rw [LinearEquiv.coe_trans, LinearEquiv.coe_trans, ← comp_assoc, h', comp_assoc, h, comp_assoc]

/-- In a commuting square `f' ∘ d = e ∘ f` with semilinear horizontal maps, `f` sends
the kernel of the linear map `d` into the kernel of the linear map `e`. -/
theorem map_mem_ker_of_comp_eq {S : Type*} [Semiring S] {P Q : Type*}
    [AddCommMonoid P] [Module S P] [AddCommMonoid Q] [Module S Q] {σ : R →+* S}
    {d : M →ₗ[R] M'} {e : P →ₗ[S] Q} (f : M →ₛₗ[σ] P)
    {f' : M' →ₛₗ[σ] Q} (hf : f' ∘ₛₗ d = e ∘ₛₗ f) {x : M}
    (hx : x ∈ ker d) : f x ∈ ker e := by
  rw [mem_ker, ← comp_apply e f, ← hf, comp_apply, mem_ker.mp hx, map_zero]

/-- In a commuting square `f' ∘ d = e ∘ f` with `e ∘ e' = 0` and `f'` injective, if `e' c = f a`
then `d a = 0`. For a chain map `f' = f`, an element mapped to a boundary is a cycle. -/
theorem apply_eq_zero_of_apply_eq {N'' : Type*} [AddCommMonoid N''] [Module R N'']
    {d : M →ₗ[R] M'} {e : N →ₗ[R] N'} {e' : N'' →ₗ[R] N} {f : M →ₗ[R] N}
    {f' : M' →ₗ[R] N'} (he : e ∘ₗ e' = 0) (hf : f' ∘ₗ d = e ∘ₗ f)
    (hinj : Function.Injective f') {c : N''} {a : M} (hc : e' c = f a) : d a = 0 := by
  apply hinj
  rw [map_zero, ← comp_apply, hf, comp_apply, ← hc, ← comp_apply, he, LinearMap.zero_apply]

/-- In a commuting square `g ∘ e₁ = e₂ ∘ f` of linear maps with `e₁` surjective and `e₂`
injective, `e₁` carries the kernel of `f` onto that of `g`. -/
theorem map_ker_eq_ker_of_comp_eq (f : M →ₗ[R] N) {g : M' →ₗ[R] N'} {e₁ : M →ₗ[R] M'}
    {e₂ : N →ₗ[R] N'} (he₁ : Function.Surjective e₁) (he₂ : Function.Injective e₂)
    (h : g ∘ₗ e₁ = e₂ ∘ₗ f) :
    (ker f).map e₁ = ker g := by
  rw [← ker_comp_of_ker_eq_bot f (ker_eq_bot_of_injective he₂), ← h, ker_comp,
    Submodule.map_comap_eq_of_surjective he₁]

/-- The restriction of an injective linear map to submodules is injective. -/
theorem injective_restrict {f : M →ₗ[R] N} {p : Submodule R M} {q : Submodule R N}
    (hf : Function.Injective f) (h : ∀ x ∈ p, f x ∈ q) : Function.Injective (f.restrict h) :=
  fun _ _ hxy ↦ Subtype.ext (hf (congrArg Subtype.val hxy))

/-- If a linear form `φ` takes the value `1` at `w`, the map `z ↦ φ z • w` has the same kernel
as `φ`. -/
theorem ker_smulRight_of_apply_eq_one {φ : M →ₗ[R] R} {w : M} (hw : φ w = 1) :
    ker (φ.smulRight w) = ker φ := by
  ext z
  simp only [mem_ker, smulRight_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, zero_smul]⟩
  simpa [hw] using congrArg φ h

/-- Scaling a semilinear map by a unit preserves its kernel. -/
@[simp]
theorem ker_units_smul {S R₂ M₂ : Type*} [Semiring R₂] [AddCommMonoid M₂] [Module R₂ M₂]
    {τ₁₂ : R →+* R₂} [Monoid S] [DistribMulAction S M₂] [SMulCommClass R₂ S M₂]
    (f : M →ₛₗ[τ₁₂] M₂) (c : Sˣ) : ker (c • f) = ker f := by
  ext x
  rw [mem_ker, Units.smul_def, LinearMap.smul_apply, c.isUnit.smul_eq_zero, mem_ker]

/-- Scaling a semilinear map by a nonzero scalar preserves its kernel when the scalar action on
the codomain has no zero divisors. -/
@[simp]
theorem ker_smul_of_ne_zero {S R₂ M₂ : Type*} [Semiring R₂] [AddCommMonoid M₂] [Module R₂ M₂]
    {τ₁₂ : R →+* R₂} [Zero S] [DistribSMul S M₂] [SMulCommClass R₂ S M₂]
    [NoZeroSMulDivisors S M₂] (f : M →ₛₗ[τ₁₂] M₂) {c : S} (hc : c ≠ 0) :
    ker (c • f) = ker f := by
  ext x
  simp only [mem_ker, LinearMap.smul_apply]
  exact ⟨fun h ↦ (NoZeroSMulDivisors.eq_zero_or_eq_zero_of_smul_eq_zero h).resolve_left hc,
    fun h ↦ by rw [h, smul_zero]⟩

section EquivOfSurjectiveOfKerEq

variable {P₁ : Type*} [AddCommGroup P₁] [Module R P₁]

/-- For linear maps `g : M →ₗ[R] P₁` and `h : M →ₗ[R] N'` over a semiring `R` with equal kernels,
if `g` is surjective and its codomain `P₁` is an additive group, then `g` and `h` identify the
same pairs of elements of `M`. -/
theorem apply_eq_iff_of_ker_eq {g : M →ₗ[R] P₁} {h : M →ₗ[R] N'}
    (hg : Function.Surjective g) (hk : ker g = ker h) (x y : M) : g x = g y ↔ h x = h y := by
  obtain ⟨z, hz⟩ := hg (-g y)
  have hyz_g : g (y + z) = 0 := by rw [map_add, hz, add_neg_cancel]
  have hyz_h : h y + h z = 0 := by
    rw [← map_add]
    exact mem_ker.mp (hk ▸ mem_ker.mpr hyz_g)
  constructor
  · intro hxy
    have hxz_h : h x + h z = 0 := by
      rw [← map_add]
      exact mem_ker.mp (hk ▸ mem_ker.mpr (by rw [map_add, hxy, hz, add_neg_cancel]))
    exact left_neg_eq_right_neg hxz_h ((add_comm _ _).trans hyz_h)
  · intro hxy
    have hxz_g : g x + g z = 0 := by
      rw [← map_add]
      exact mem_ker.mp (hk.symm ▸ mem_ker.mpr (by rw [map_add, hxy, hyz_h]))
    exact left_neg_eq_right_neg hxz_g (by rw [hz, neg_add_cancel])

/-- Two surjective linear maps `g : M →ₗ[R] P₁` and `h : M →ₗ[R] N'` over a semiring `R` with
the same kernel identify their codomains, provided the first codomain `P₁` is an additive group. -/
noncomputable def equivOfSurjectiveOfKerEq (g : M →ₗ[R] P₁) (h : M →ₗ[R] N')
    (hg : Function.Surjective g) (hh : Function.Surjective h) (hk : ker g = ker h) :
    P₁ ≃ₗ[R] N' :=
  let e : (ModuleCon.ker g.toDistribMulActionHom).Quotient ≃ₗ[R]
      (ModuleCon.ker h.toDistribMulActionHom).Quotient :=
    { Quotient.congrRight (apply_eq_iff_of_ker_eq hg hk) with
      map_add' := fun x y ↦ Quotient.inductionOn₂ x y fun _ _ ↦ rfl
      map_smul' := fun _ x ↦ Quotient.inductionOn x fun _ ↦ rfl }
  (ModuleCon.quotientKerEquivOfSurjective g hg).symm.trans
    (e.trans (ModuleCon.quotientKerEquivOfSurjective h hh))

/-- The equivalence sends the image of an element under the first map to its image under
the second map. -/
@[simp]
theorem equivOfSurjectiveOfKerEq_apply (g : M →ₗ[R] P₁) (h : M →ₗ[R] N')
    (hg : Function.Surjective g) (hh : Function.Surjective h) (hk : ker g = ker h) (x : M) :
    g.equivOfSurjectiveOfKerEq h hg hh hk (g x) = h x := by
  -- `ModuleCon.quotientKerEquivOfSurjective` sends `mk' x` to `g x` (resp. `h x`) by definition,
  -- and `Quotient.congrRight` fixes the class of `x`.
  have hsymm : (ModuleCon.quotientKerEquivOfSurjective g hg).symm (g x) =
      (ModuleCon.ker g.toDistribMulActionHom).mk' x :=
    (LinearEquiv.symm_apply_eq _).mpr rfl
  rw [equivOfSurjectiveOfKerEq, LinearEquiv.trans_apply, LinearEquiv.trans_apply, hsymm]
  rfl

/-- The inverse equivalence sends the image of an element under the second map to its image
under the first map. -/
@[simp]
theorem equivOfSurjectiveOfKerEq_symm_apply (g : M →ₗ[R] P₁) (h : M →ₗ[R] N')
    (hg : Function.Surjective g) (hh : Function.Surjective h) (hk : ker g = ker h) (x : M) :
    (g.equivOfSurjectiveOfKerEq h hg hh hk).symm (h x) = g x :=
  (LinearEquiv.symm_apply_eq _).mpr (equivOfSurjectiveOfKerEq_apply g h hg hh hk x).symm

end EquivOfSurjectiveOfKerEq

section EquivKerOfCompEqIdSub

variable {P₁ P₂ : Type*} [AddCommMonoid P₁] [Module R P₁] [AddCommGroup P₂] [Module R P₂]
  {i : P₁ →ₗ[R] P₂} {s : P₂ →ₗ[R] P₁} {q : P₂ →ₗ[R] P₂}

/-- A retract cut out by an idempotent is a kernel: if `s ∘ i = id` and `i ∘ s = id - q`, then `i`
identifies `P₁` with the kernel of `q`, with inverse the restriction of `s`. -/
def equivKerOfCompEqIdSub (h : s ∘ₗ i = id) (hq : i ∘ₗ s = id - q) : P₁ ≃ₗ[R] ker q :=
  have hl : Function.LeftInverse s i := DFunLike.congr_fun h
  (LinearEquiv.ofLeftInverse hl).trans <| LinearEquiv.ofEq _ _ <| by
    -- `i (s z) = z - q z`: so `z = i (s z)` when `q z = 0`, and `q (i x) = 0` as `s (i x) = x`.
    have hz (z : P₂) : i (s z) = z - q z := DFunLike.congr_fun hq z
    ext z
    refine ⟨?_, fun hqz ↦ ⟨s z, by rw [hz, mem_ker.1 hqz, sub_zero]⟩⟩
    rintro ⟨x, rfl⟩
    have h' := hz (i x)
    rw [hl x] at h'
    exact mem_ker.2 (sub_eq_self.1 h'.symm)

/-- The identification of `P₁` with the kernel of `q` is `i`. -/
@[simp]
theorem coe_equivKerOfCompEqIdSub_apply (h : s ∘ₗ i = id) (hq : i ∘ₗ s = id - q) (x : P₁) :
    (equivKerOfCompEqIdSub h hq x : P₂) = i x :=
  (rfl)

/-- The inverse of the identification of `P₁` with the kernel of `q` is the restriction of `s`. -/
@[simp]
theorem equivKerOfCompEqIdSub_symm_apply (h : s ∘ₗ i = id) (hq : i ∘ₗ s = id - q) (z : ker q) :
    (equivKerOfCompEqIdSub h hq).symm z = s z :=
  (rfl)

end EquivKerOfCompEqIdSub

/-- **Common kernels are invariant under an invertible change of coordinates**: if
`a * d - b * c` is a unit, then `a • f + b • g` and `c • f + d • g` vanish together exactly where
`f` and `g` do. -/
theorem ker_smul_add_smul_inf_ker_smul_add_smul {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (f g : M →ₗ[R] N) {a b c d : R}
    (h : IsUnit (a * d - b * c)) :
    ker (a • f + b • g) ⊓ ker (c • f + d • g) = ker f ⊓ ker g := by
  refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · have h1 : a • f x + b • g x = 0 := by simpa using hx.1
    have h2 : c • f x + d • g x = 0 := by simpa using hx.2
    refine Submodule.mem_inf.2 ⟨?_, ?_⟩ <;> rw [mem_ker, ← h.smul_left_cancel, smul_zero]
    · linear_combination (norm := module) d • h1 - b • h2
    · linear_combination (norm := module) a • h2 - c • h1
  · have h1 : f x = 0 := hx.1
    have h2 : g x = 0 := hx.2
    simp [h1, h2]

end LinearMap

namespace Finset

/-- The kernels of finitely many nonzero semilinear maps are finitely many proper submodules
covering every point at which one of the maps vanishes. -/
theorem exists_finset_ne_top_forall_exists_mem_of_apply_eq_zero
    {R S M N P : Type*} [Semiring R] [Semiring S] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module S N] {σ : R →+* S} (s : Finset P)
    (f : P → M →ₛₗ[σ] N) (hf : ∀ p ∈ s, f p ≠ 0) :
    ∃ U : Finset (Submodule R M), (∀ W ∈ U, W ≠ ⊤) ∧
      ∀ x : M, ∀ p ∈ s, f p x = 0 → ∃ W ∈ U, x ∈ W := by
  classical
  exact ⟨s.image fun p ↦ LinearMap.ker (f p),
    Finset.forall_mem_image.mpr fun p hp ↦ LinearMap.ker_eq_top.not.mpr (hf p hp),
    fun x p hp hx ↦ ⟨_, Finset.mem_image_of_mem _ hp, LinearMap.mem_ker.mpr hx⟩⟩

end Finset
