/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Flat.Basic
import TauCeti.Algebra.DirectSum.BaseChange
import TauCeti.LinearAlgebra.End.DiagonalAction
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Basic identities for Lie algebra base change and scalar restriction

The additive identification between a scalar-restricted Lie ring and its original carrier
preserves brackets, and iterating the action of a pure tensor `a ⊗ₜ[R] u` on `A ⊗[R] M` multiplies
the scalar factor by `a ^ m` while iterating the action of `u` on `M`. Bracket bounds between
submodules that need not be Lie submodules also pass to the base change.

## Main results

* `RestrictScalars.addEquiv_lie`: the additive identification for scalar restriction preserves the
  Lie bracket.
* `LieAlgebra.ExtendScalars.map_lieHomId_eq_rTensor`: a change of coefficients acts by
  `LinearMap.rTensor`.
* `LieAlgebra.ExtendScalars.map_smulₛₗ`: the extension of a Lie homomorphism along a homomorphism of
  coefficient algebras is semilinear.
* `LieAlgebra.ExtendScalars.toEnd_pow_tmul` and `LieAlgebra.ExtendScalars.ad_pow_tmul`: iterated
  action and adjoint powers of a pure tensor `a ⊗ₜ[R] u` on `b ⊗ₜ[R] v`.
* `LieAlgebra.ExtendScalars.mem_baseChange_ker_toEnd_iff`: over a flat extension of scalars the
  kernel of the action of `1 ⊗ₜ x` is the extension of the kernel of the action of `x`.
* `LieAlgebra.ExtendScalars.baseChange_flip_toEnd_apply`: the extension of scalars of `x ↦ ⁅x, m⁆`
  is the bracket with `1 ⊗ₜ m`.
* `LieAlgebra.ExtendScalars.isLieAbelian_of_lie_mem_smul_top`: if `⁅L, L⁆ ⊆ I L` and `I` dies in
  `A`, then `A ⊗[R] L` is abelian.
* `LieModule.IsTrivial.baseChange`: extension of scalars preserves trivial Lie modules, and in
  particular abelian Lie algebras.
* `LieModule.isNilpotent_toEnd_one_tmul`: if `x` acts nilpotently, then so does `1 ⊗ x` after
  extension of scalars.
* `LieModule.IsFaithful.baseChange`: extension of scalars to an algebra that is projective as a
  module preserves faithfulness.
* `Submodule.lie_mem_baseChange`: a bound `⁅p, q⁆ ⊆ r` on brackets of plain submodules survives
  base change, the submodule counterpart of `LieSubmodule.lie_baseChange`.
* `Submodule.exists_mem_baseChange_add_lie_mem`: transversality of a submodule to the vectors
  `⁅x, m⁆` survives base change.
* `Submodule.eq_zero_of_mem_baseChange_of_lie_mem`: injectivity of `x ↦ ⁅x, m⁆` modulo a submodule
  survives flat base change.
* `DirectSum.IsInternal.exists_linearEquiv_lie_sum_tmul`: for a decomposition `L = ⨁ W μ`, which
  need not be a Lie grading, the bracket with a sum of homogeneous elements `gⱼ` is conjugate over
  `A` to the bracket with `∑ⱼ ψⱼ gⱼ` for suitable `ψⱼ ∈ A`, by an automorphism that preserves the
  decomposition.

## References

* `Mathlib.Algebra.Lie.BaseChange`, for the inherited Lie-ring structure on `RestrictScalars` and
  `LieAlgebra.ExtendScalars.bracket_tmul`.
-/

public section

/-- The additive identification for scalar restriction preserves the Lie bracket. -/
@[simp]
theorem RestrictScalars.addEquiv_lie {R A L : Type*} [LieRing L]
    (x y : RestrictScalars R A L) :
    RestrictScalars.addEquiv R A L ⁅x, y⁆ =
      ⁅RestrictScalars.addEquiv R A L x, RestrictScalars.addEquiv R A L y⁆ := rfl

namespace LieAlgebra.ExtendScalars

open scoped TensorProduct

/-- The Lie homomorphism on scalar extensions acts by the tensor product of its linear maps. -/
theorem map_apply {R A B L L' : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']
    (f : A →ₐ[R] B) (g : L →ₗ⁅R⁆ L') (z : A ⊗[R] L) :
    map f g z = TensorProduct.map f.toLinearMap g.toLinearMap z := rfl

/-- A change of coefficients on `A ⊗[R] L` acts by `LinearMap.rTensor`. -/
theorem map_lieHomId_eq_rTensor {R A B L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] [LieRing L] [LieAlgebra R L] (f : A →ₐ[R] B) (z : A ⊗[R] L) :
    map f LieHom.id z = f.toLinearMap.rTensor L z := by
  have h : ((LieHom.id : L →ₗ⁅R⁆ L) : L →ₗ[R] L) = LinearMap.id := by ext; simp
  rw [map_apply, h, LinearMap.rTensor_def]

/-- The extension `f ⊗ g` of a Lie homomorphism `g` along a homomorphism `f : A → B` of coefficient
algebras is semilinear over `f`. -/
@[simp]
protected theorem map_smulₛₗ {R A B L L' : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']
    (f : A →ₐ[R] B) (g : L →ₗ⁅R⁆ L') (a : A) (z : A ⊗[R] L) :
    map f g (a • z) = f a • map f g z := by
  rw [map_apply, map_apply, AlgHom.tensorProduct_map_smul]

/-- Iterating the `S`-linear action of a pure tensor `a ⊗ₜ[R] u` on `b ⊗ₜ[R] v` in the extended
Lie module `A ⊗[R] M` raises `a` to the `m`-th power and iterates the action of `u` on `v`.

Quantifying over `S` lets the same identity serve both the `A`-linear action on `A ⊗[R] M` and,
when `M = L`, the `R`-linear adjoint action on `A ⊗[R] L`. -/
theorem toEnd_pow_tmul {S R A L M : Type*} [CommRing S] [CommRing R] [CommRing A] [Algebra R A]
    [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M] [LieRingModule L M]
    [LieModule R L M] [LieAlgebra S (A ⊗[R] L)] [Module S (A ⊗[R] M)]
    [LieModule S (A ⊗[R] L) (A ⊗[R] M)] (a b : A) (u : L) (v : M) (m : ℕ) :
    (LieModule.toEnd S (A ⊗[R] L) (A ⊗[R] M) (a ⊗ₜ[R] u) ^ m) (b ⊗ₜ[R] v) =
      (a ^ m * b) ⊗ₜ[R] ((LieModule.toEnd R L M u ^ m) v) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, LieModule.toEnd_apply_apply, ih,
      LieAlgebra.ExtendScalars.bracket_tmul, pow_succ', mul_assoc,
      pow_succ', mul_apply_eq_comp, LieModule.toEnd_apply_apply]

/-- Iterating the `S`-linear adjoint action of a pure tensor `a ⊗ₜ[R] u` on `b ⊗ₜ[R] v` in the
extended Lie algebra `A ⊗[R] L` raises `a` to the `m`-th power and iterates `ad R L u` on `v`. -/
theorem ad_pow_tmul {S R A L : Type*} [CommRing S] [CommRing R] [CommRing A] [Algebra R A]
    [LieRing L] [LieAlgebra R L] [LieAlgebra S (A ⊗[R] L)] (a b : A) (u v : L) (m : ℕ) :
    (LieAlgebra.ad S (A ⊗[R] L) (a ⊗ₜ[R] u) ^ m) (b ⊗ₜ[R] v) =
      (a ^ m * b) ⊗ₜ[R] ((LieAlgebra.ad R L u ^ m) v) :=
  toEnd_pow_tmul a b u v m

/-- **The kernel of `1 ⊗ x` after a flat extension of scalars.** The elements of `A ⊗ M` that are
annihilated by `1 ⊗ x` are those of the extension of the kernel of `x` on `M`. For `M = L` they form
the centralizer of `1 ⊗ x`. -/
theorem mem_baseChange_ker_toEnd_iff {R A L M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Module.Flat R A] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]
    [LieRingModule L M] [LieModule R L M] {x : L} {z : A ⊗[R] M} :
    z ∈ (LieModule.toEnd R L M x).ker.baseChange A ↔ ⁅(1 : A) ⊗ₜ[R] x, z⁆ = 0 := by
  rw [← LinearMap.ker_baseChange_of_flat, ← LieModule.toEnd_baseChange, LinearMap.mem_ker,
    LieModule.toEnd_apply_apply]

/-- The extension of scalars of the map `x ↦ ⁅x, m⁆` is the bracket with `1 ⊗ₜ m`. -/
theorem baseChange_flip_toEnd_apply {R A L M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M] [LieRingModule L M]
    [LieModule R L M] (x : A ⊗[R] L) (m : M) :
    ((LieModule.toEnd R L M : L →ₗ[R] Module.End R M).flip m).baseChange A x =
      ⁅x, (1 : A) ⊗ₜ[R] m⁆ := by
  induction x using TensorProduct.inductionOn with
  | tmul a x => simp
  | add x y hx hy => rw [map_add, hx, hy, add_lie (M := A ⊗[R] M)]

/-- **A base change that kills the brackets is abelian.** If every bracket `⁅x, y⁆` of `L` lies in
`I • L` for an ideal `I` of `R` that `algebraMap R A` sends to zero, then `A ⊗[R] L` is abelian.
For `A = R ⧸ I` this says that `L / I L` is abelian as soon as `⁅L, L⁆ ⊆ I L`. -/
theorem isLieAbelian_of_lie_mem_smul_top {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [LieRing L] [LieAlgebra R L] {I : Ideal R} (hI : I ≤ RingHom.ker (algebraMap R A))
    (h : ∀ x y : L, ⁅x, y⁆ ∈ I • (⊤ : Submodule R L)) : IsLieAbelian (A ⊗[R] L) := by
  -- On pure tensors the bracket is `(a * b) ⊗ ⁅x, y⁆`, and `A ⊗[R] -` kills `I • L`.
  have hkill (c : A) {z : L} (hz : z ∈ I • (⊤ : Submodule R L)) : c ⊗ₜ[R] z = 0 := by
    refine Submodule.smul_induction_on hz (fun r hr w _ ↦ ?_) fun w₁ w₂ h₁ h₂ ↦ ?_
    · rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, hI hr, zero_mul,
        TensorProduct.zero_tmul]
    · rw [TensorProduct.tmul_add, h₁, h₂, add_zero]
  refine ⟨fun s t ↦ ?_⟩
  induction s using TensorProduct.inductionOn with
  | add s₁ s₂ h₁ h₂ => rw [add_lie, h₁, h₂, add_zero]
  | tmul a x =>
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => rw [lie_add, h₁, h₂, add_zero]
    | tmul b y => rw [LieAlgebra.ExtendScalars.bracket_tmul, hkill _ (h x y)]

end LieAlgebra.ExtendScalars

open scoped TensorProduct in
/-- Extending scalars preserves trivial Lie modules. For the adjoint module, this says that the
extension of scalars of an abelian Lie algebra is abelian. -/
instance LieModule.IsTrivial.baseChange {R A L M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M] [LieRingModule L M]
    [LieModule R L M] [IsTrivial L M] : IsTrivial (A ⊗[R] L) (A ⊗[R] M) where
  trivial x m := by
    induction x with
    | tmul a x =>
      induction m with
      | tmul b m =>
        rw [LieAlgebra.ExtendScalars.bracket_tmul, trivial_lie_zero, TensorProduct.tmul_zero]
      | add m n hm hn => rw [lie_add, hm, hn, add_zero]
    | add x y hx hy => rw [add_lie (M := A ⊗[R] M), hx, hy, add_zero]

open scoped TensorProduct in
/-- **Extension of scalars preserves elements that act nilpotently.** -/
theorem LieModule.isNilpotent_toEnd_one_tmul {R A L M : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M] [LieRingModule L M]
    [LieModule R L M] {x : L} (hx : _root_.IsNilpotent (toEnd R L M x)) :
    _root_.IsNilpotent (toEnd A (A ⊗[R] L) (A ⊗[R] M) (1 ⊗ₜ x)) := by
  rw [toEnd_baseChange]
  exact hx.map (Module.End.baseChangeHom R A M)

open scoped TensorProduct in
/-- **Extension of scalars preserves faithfulness**, for a coefficient algebra that is projective as
a module, for example for an extension of fields. No finiteness is needed. -/
instance LieModule.IsFaithful.baseChange {R A L M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Module.Projective R A] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]
    [LieRingModule L M] [LieModule R L M] [IsFaithful R L M] :
    IsFaithful A (A ⊗[R] L) (A ⊗[R] M) := by
  -- Faithfulness embeds `L` in the product `M → M`, by the maps `f m : y ↦ ⁅y, m⁆`.
  let f (m : M) : L →ₗ[R] M := (toEnd R L M : L →ₗ[R] Module.End R M).flip m
  have hf : Function.Injective (LinearMap.pi f) := (injective_iff_map_eq_zero _).mpr fun y hy ↦
    (isFaithful_iff' R L M).mp inferInstance y (congrFun hy)
  refine (isFaithful_iff' ..).mpr fun x hx ↦ ?_
  apply Module.Flat.lTensor_preserves_injective_linearMap (M := A) _ hf
  apply TensorProduct.piRightHom_injective R
  rw [TensorProduct.piRightHom_lTensor_pi, map_zero, map_zero]
  funext m
  rw [← LinearMap.baseChange_eq_lTensor, LieAlgebra.ExtendScalars.baseChange_flip_toEnd_apply, hx,
    Pi.zero_apply]

namespace Submodule

open scoped TensorProduct

variable {R A L M : Type*} [CommRing R] [CommRing A] [Algebra R A] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- Base change respects a bracket bound between submodules: if `⁅x, m⁆ ∈ r` whenever `x ∈ p`
and `m ∈ q`, then the same holds for `p.baseChange A`, `q.baseChange A` and `r.baseChange A`.
Unlike `LieSubmodule.lie_baseChange`, none of `p`, `q`, `r` need be a Lie submodule. -/
theorem lie_mem_baseChange {p : Submodule R L} {q r : Submodule R M}
    (h : ∀ {x : L} {m : M}, x ∈ p → m ∈ q → ⁅x, m⁆ ∈ r) {x : A ⊗[R] L} {m : A ⊗[R] M}
    (hx : x ∈ p.baseChange A) (hm : m ∈ q.baseChange A) : ⁅x, m⁆ ∈ r.baseChange A := by
  rw [baseChange_eq_span] at hx hm
  induction hx, hm using span_induction₂ with
  | mem_mem x m hx hm =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hm
    simpa using tmul_mem_baseChange_of_mem 1 (h ha hb)
  | zero_left m _ => simpa only [zero_lie (L := A ⊗[R] L) m] using zero_mem _
  | zero_right x _ => simpa only [lie_zero] using zero_mem _
  | add_left x₁ x₂ m _ _ _ h₁ h₂ =>
    simpa only [add_lie (L := A ⊗[R] L) x₁ x₂ m] using add_mem h₁ h₂
  | add_right x m₁ m₂ _ _ _ h₁ h₂ => simpa only [lie_add] using add_mem h₁ h₂
  | smul_left a x m _ _ hxm => simpa only [smul_lie (L := A ⊗[R] L) a x m] using smul_mem _ a hxm
  | smul_right a x m _ _ hxm => simpa only [lie_smul] using smul_mem _ a hxm

/-- If every `v ∈ p` can be moved into `r` by adding `⁅x, m⁆` for some `x ∈ q`, then every vector of
`p.baseChange A` can be moved into `r.baseChange A` by adding `⁅x, 1 ⊗ₜ m⁆` for some
`x ∈ q.baseChange A`. -/
theorem exists_mem_baseChange_add_lie_mem {m : M} {p r : Submodule R M} {q : Submodule R L}
    (h : ∀ v ∈ p, ∃ x ∈ q, v + ⁅x, m⁆ ∈ r) {v : A ⊗[R] M} (hv : v ∈ p.baseChange A) :
    ∃ x ∈ q.baseChange A, v + ⁅x, (1 : A) ⊗ₜ[R] m⁆ ∈ r.baseChange A := by
  rw [baseChange_eq_span] at hv
  induction hv using span_induction with
  | mem v hv =>
    obtain ⟨v, hv, rfl⟩ := hv
    obtain ⟨x, hx, hxv⟩ := h v hv
    exact ⟨1 ⊗ₜ x, tmul_mem_baseChange_of_mem 1 hx, by
      simpa [TensorProduct.tmul_add] using tmul_mem_baseChange_of_mem (1 : A) hxv⟩
  | zero => exact ⟨0, zero_mem _, by
      rw [zero_lie (L := A ⊗[R] L) ((1 : A) ⊗ₜ[R] m), add_zero]; exact zero_mem _⟩
  | add v w _ _ hv hw =>
    obtain ⟨x, hx, hxv⟩ := hv
    obtain ⟨y, hy, hyw⟩ := hw
    refine ⟨x + y, add_mem hx hy, ?_⟩
    rw [add_lie (L := A ⊗[R] L) x y ((1 : A) ⊗ₜ[R] m), add_add_add_comm]
    exact add_mem hxv hyw
  | smul a v _ hv =>
    obtain ⟨x, hx, hxv⟩ := hv
    refine ⟨a • x, smul_mem _ a hx, ?_⟩
    rw [smul_lie (L := A ⊗[R] L) a x ((1 : A) ⊗ₜ[R] m), ← smul_add]
    exact smul_mem _ a hxv

/-- If `x ↦ ⁅x, m⁆` is injective from `q` to `M ⧸ r`, then `x ↦ ⁅x, 1 ⊗ₜ m⁆` is injective from
`q.baseChange A` to the quotient by `r.baseChange A`, for a flat algebra `A`. -/
theorem eq_zero_of_mem_baseChange_of_lie_mem [Module.Flat R A] {m : M} {r : Submodule R M}
    {q : Submodule R L} (h : ∀ x ∈ q, ⁅x, m⁆ ∈ r → x = 0) {x : A ⊗[R] L}
    (hx : x ∈ q.baseChange A) (hxr : ⁅x, (1 : A) ⊗ₜ[R] m⁆ ∈ r.baseChange A) : x = 0 := by
  let g : L →ₗ[R] M := (LieModule.toEnd R L M : L →ₗ[R] Module.End R M).flip m
  have hbot : q ⊓ r.comap g = ⊥ := (Submodule.eq_bot_iff _).2 fun z hz ↦ h z hz.1 hz.2
  rw [← mem_bot A, ← baseChange_bot, ← hbot, baseChange_inf_of_flat, baseChange_comap_of_flat,
    mem_inf, mem_comap, LieAlgebra.ExtendScalars.baseChange_flip_toEnd_apply]
  exact ⟨hx, hxr⟩

end Submodule

open scoped TensorProduct in
/-- **Rescaling a sum of homogeneous elements.** Let `L = ⨁ W μ`, and let `g j` be homogeneous: the
bracket with `g j` maps `W μ` to `W (τ j μ)`. If there are units `s μ` of `A` with
`s (τ j μ) = s μ * ψ j`, then some `A`-linear automorphism of `A ⊗ L` preserves the extensions of
all sums of the `W μ` and carries the bracket with `∑ⱼ gⱼ` to the bracket with `∑ⱼ ψⱼ gⱼ`. -/
theorem DirectSum.IsInternal.exists_linearEquiv_lie_sum_tmul {R A L Λ J : Type*} [CommRing R]
    [CommRing A] [Algebra R A] [LieRing L] [LieAlgebra R L] [DecidableEq Λ] [Fintype J]
    {W : Λ → Submodule R L} (hW : DirectSum.IsInternal W) {g : J → L} {τ : J → Λ → Λ}
    (hg : ∀ j μ, ∀ y ∈ W μ, ⁅y, g j⁆ ∈ W (τ j μ)) {ψ : J → A} {s : Λ → Aˣ}
    (hs : ∀ j μ, (s (τ j μ) : A) = s μ * ψ j) :
    ∃ σ : (A ⊗[R] L) ≃ₗ[A] A ⊗[R] L,
      (∀ (V : Set Λ) (x : A ⊗[R] L),
        σ x ∈ (⨆ μ ∈ V, W μ).baseChange A ↔ x ∈ (⨆ μ ∈ V, W μ).baseChange A) ∧
      ∀ y : A ⊗[R] L, σ ⁅y, 1 ⊗ₜ[R] ∑ j, g j⁆ = ⁅σ y, ∑ j, ψ j ⊗ₜ[R] g j⁆ := by
  -- `δ u` multiplies the extension of `W μ` by `u μ`.
  let δ := (hW.baseChange (S := A)).diagonalAlgHom
  have hδ (u : Λ → A) {μ} {z} (hz : z ∈ (W μ).baseChange A) : δ u z = u μ • z :=
    (hW.baseChange (S := A)).diagonalAlgHom_apply_of_mem u hz
  have hmem (u : Λ → A) (V : Set Λ) {z} (hz : z ∈ (⨆ μ ∈ V, W μ).baseChange A) :
      δ u z ∈ (⨆ μ ∈ V, W μ).baseChange A := by
    suffices (⨆ μ ∈ V, W μ).baseChange A ≤ ((⨆ μ ∈ V, W μ).baseChange A).comap (δ u) from this hz
    simp only [Submodule.baseChange_iSup]
    refine iSup₂_le fun μ hμ z hz ↦ ?_
    rw [Submodule.mem_comap, hδ u hz]
    exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ hz))
  have hinv {u v : Λ → A} (huv : u * v = 1) : δ u ∘ₗ δ v = LinearMap.id := by
    rw [← Module.End.mul_eq_comp, ← map_mul, huv, map_one, Module.End.one_eq_id]
  let σ : (A ⊗[R] L) ≃ₗ[A] A ⊗[R] L := .ofLinearMap (δ fun μ ↦ s μ) (δ fun μ ↦ ↑(s μ)⁻¹)
    (hinv (funext fun μ ↦ (s μ).mul_inv)) (hinv (funext fun μ ↦ (s μ).inv_mul))
  refine ⟨σ, fun V x ↦ ⟨fun h ↦ ?_, hmem _ V⟩, fun y ↦ ?_⟩
  · rw [← σ.symm_apply_apply x]
    exact hmem _ V h
  simp only [σ, LinearEquiv.coe_ofLinearMap]
  induction y with
  | add y z hy hz => rw [add_lie, map_add, map_add, add_lie, hy, hz]
  | tmul c y =>
    induction y using hW.induction with
    | zero => simp
    | add y z hy hz => rw [TensorProduct.tmul_add, add_lie, map_add, map_add, add_lie, hy, hz]
    | mem μ y hy =>
      simp only [hδ _ (Submodule.tmul_mem_baseChange_of_mem c hy), TensorProduct.tmul_sum,
        lie_sum, map_sum, LieAlgebra.ExtendScalars.bracket_tmul, mul_one,
        hδ _ (Submodule.tmul_mem_baseChange_of_mem c (hg _ μ y hy)), hs,
        TensorProduct.smul_tmul', smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_right_comm, mul_assoc _ c]
