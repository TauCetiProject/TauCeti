/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Semisimple
public import TauCeti.LinearAlgebra.End.LocallyNilpotent
public import TauCeti.LinearAlgebra.Prod.Shear
public import TauCeti.RingTheory.Nilpotent.Log
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.LinearAlgebra.Prod
import TauCeti.RingTheory.Nilpotent.Pi
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.RingTheory.SimpleModule.Basic

/-!
# Products of endomorphisms

This file proves that nilpotence and semisimplicity are preserved by componentwise products of
endomorphisms, identifies the eigenspaces of a product `f.prodMap g`, and describes the
endomorphisms commuting with `f × g` when `f` and `g` have coprime minimal polynomials: they are
themselves componentwise products. Since the minimal polynomial of `f × g` divides the product of
those of `f` and `g`, this coprimality passes to iterated products. For `f` nilpotent and `g`
bijective, it also identifies the two summands of the Fitting decomposition of a conjugate of
`f × g` with the images of the two factors.

The endomorphisms of `V × W` that extend a given endomorphism of `V` need not be products: they are
the block upper triangular ones, `Module.End.blockTriangular`, with an arbitrary map `W → V` as
off-diagonal block.

## Main declarations

* `Module.End.prodMap_pow`: a power of `f.prodMap g` is the product of the powers.
* `Module.End.aeval_prodMap`: a polynomial in `f.prodMap g` is the product of the same polynomial in
  `f` and in `g`.
* `IsNilpotent.prodMap`: a product of nilpotent endomorphisms is nilpotent.
* `Module.End.isNilpotent_prodMap_iff`: a product of endomorphisms is nilpotent exactly when both
  factors are.
* `Module.End.wordKer_prodMap`: the vectors killed by all composites of length `d` of the family
  `(f i).prodMap (g i)` are the product of those for `f` and those for `g`.
* `Module.End.prodMap_sub_one`: `f.prodMap g - 1` is `(f - 1).prodMap (g - 1)`.
* `IsNilpotent.exp_prodMap`, `IsNilpotent.log_prodMap`: the exponential of a product of nilpotent
  endomorphisms, and the finite logarithm of a product of unipotent ones, are computed
  componentwise.
* `Module.End.IsSemisimple.prodMap`: a product of semisimple endomorphisms is semisimple.
* `Module.End.eigenspace_prodMap`: the `μ`-eigenspace of `f.prodMap g` is the product of the
  `μ`-eigenspaces of `f` and `g`.
* `Module.End.genEigenspace_prodMap`, `Module.End.iSup_maxGenEigenspace_prodMap`: the
  generalized eigenspaces of `f.prodMap g` and their span are the products of those of `f` and `g`.
* `Module.End.commute_prodMap_iff_of_isCoprime`: if `f` and `g` have coprime minimal polynomials,
  the endomorphisms commuting with `f × g` are the products `a × b` with `a` commuting with `f`
  and `b` commuting with `g`.
* `Module.End.isCoprime_minpoly_prodMap`: a polynomial coprime to the minimal polynomials of `f`
  and `g` is coprime to the minimal polynomial of `f × g`.
* `LinearEquiv.endExtensionEquiv`: for `e : (V × W) ≃ₗ[K] M`, the endomorphisms of `M` extending a
  given endomorphism of `V` correspond to pairs of blocks `W → V` and `W → W`.
* `LinearEquiv.apply_mem_iSup_ker_pow_conj_prodMap_iff`,
  `LinearEquiv.apply_mem_iInf_range_pow_conj_prodMap_iff`: for `f` nilpotent and `g` bijective,
  the generalized kernel and the stable range of `e.conj (f.prodMap g)` are the images under `e`
  of the first and the second factor.
-/

public section

namespace TauCeti

open _root_.LinearMap Polynomial

section

universe u v w

section Semiring

variable {K : Type u} {V : Type v} {W : Type w}
variable [Semiring K] [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W]

/-- A power of a componentwise product of endomorphisms is the componentwise product of the
powers. -/
@[simp]
theorem _root_.Module.End.prodMap_pow (f : Module.End K V) (g : Module.End K W) (n : ℕ) :
    (f.prodMap g) ^ n = (f ^ n).prodMap (g ^ n) := by
  induction n with
  | zero => exact LinearMap.prodMap_one.symm
  | succ n hn => rw [pow_succ, pow_succ, pow_succ, hn, LinearMap.prodMap_mul]

/-- The componentwise product of two nilpotent endomorphisms is nilpotent. -/
theorem _root_.IsNilpotent.prodMap {f : Module.End K V} {g : Module.End K W}
    (hf : IsNilpotent f) (hg : IsNilpotent g) : IsNilpotent (f.prodMap g) := by
  obtain ⟨m, hm⟩ := hf
  obtain ⟨n, hn⟩ := hg
  refine ⟨m + n, ?_⟩
  rw [Module.End.prodMap_pow, pow_add, hm, zero_mul, pow_add, hn, mul_zero,
    LinearMap.prodMap_zero]

/-- A componentwise product of endomorphisms is nilpotent exactly when both factors are. -/
@[simp]
theorem _root_.Module.End.isNilpotent_prodMap_iff {f : Module.End K V} {g : Module.End K W} :
    IsNilpotent (f.prodMap g) ↔ IsNilpotent f ∧ IsNilpotent g := by
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨hf, hg⟩ ↦ hf.prodMap hg⟩
  rw [Module.End.prodMap_pow, ← LinearMap.prodMap_zero, LinearMap.prodMap_inj] at hn
  exact ⟨⟨n, hn.1⟩, ⟨n, hn.2⟩⟩

/-- The word kernel of the product family `i ↦ (f i).prodMap (g i)` is the product of the word
kernels of `f` and `g`. -/
@[simp]
theorem _root_.Module.End.wordKer_prodMap {ι : Type*} (f : ι → Module.End K V)
    (g : ι → Module.End K W) (d : ℕ) :
    Module.End.wordKer (fun i ↦ (f i).prodMap (g i)) d =
      (Module.End.wordKer f d).prod (Module.End.wordKer g d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    ext ⟨x, y⟩
    simp only [Module.End.mem_wordKer_succ, ih, Submodule.mem_prod, LinearMap.prodMap_apply,
      forall_and]

end Semiring

section AddCommGroup

variable {K : Type u} {V : Type v} {W : Type w}
variable [Semiring K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Subtracting the identity from a componentwise product of endomorphisms subtracts it from each
factor. -/
theorem _root_.Module.End.prodMap_sub_one (f : Module.End K V) (g : Module.End K W) :
    f.prodMap g - 1 = (f - 1).prodMap (g - 1) := by
  ext <;> simp

end AddCommGroup

section ExpLog

variable {K : Type u} {V : Type v} {W : Type w}
variable [Semiring K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [Module ℚ V]
  [Module ℚ W]

/-- The exponential of a componentwise product of nilpotent endomorphisms is the componentwise
product of the exponentials. -/
theorem _root_.IsNilpotent.exp_prodMap {f : Module.End K V} {g : Module.End K W}
    (hf : IsNilpotent f) (hg : IsNilpotent g) :
    IsNilpotent.exp (f.prodMap g) = (IsNilpotent.exp f).prodMap (IsNilpotent.exp g) := by
  have h : IsNilpotent (f, g) := Prod.isNilpotent_iff.2 ⟨hf, hg⟩
  rw [← LinearMap.prodMapRingHom_apply (R := K) (f := (f, g)),
    ← IsNilpotent.map_exp h, IsNilpotent.exp_prodMk hf hg, LinearMap.prodMapRingHom_apply]

/-- The finite logarithm of a componentwise product of unipotent endomorphisms is the
componentwise product of the logarithms. -/
theorem _root_.IsNilpotent.log_prodMap {f : Module.End K V} {g : Module.End K W}
    (hf : IsNilpotent (f - 1)) (hg : IsNilpotent (g - 1)) :
    IsNilpotent.log (f.prodMap g) = (IsNilpotent.log f).prodMap (IsNilpotent.log g) := by
  have h : IsNilpotent ((f, g) - 1) := Prod.isNilpotent_iff.2 ⟨hf, hg⟩
  rw [← LinearMap.prodMapRingHom_apply (R := K) (f := (f, g)),
    ← IsNilpotent.map_log h, IsNilpotent.log_prodMk hf hg, LinearMap.prodMapRingHom_apply]

end ExpLog

section CommSemiring

variable {K : Type u} {V : Type v} {W : Type w}
variable [CommSemiring K] [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W]

/-- Iterating a conjugated product acts componentwise in the product coordinates. -/
theorem _root_.LinearEquiv.pow_apply_conj_prodMap {M : Type*} [AddCommMonoid M] [Module K M]
    (e : (V × W) ≃ₗ[K] M) (f : Module.End K V) (g : Module.End K W) (n : ℕ) (x : V × W) :
    (e.conj (f.prodMap g) ^ n) (e x) = e ((f ^ n) x.1, (g ^ n) x.2) := by
  have hp := (e.conjRingEquiv.map_pow (f.prodMap g) n).symm
  rw [LinearEquiv.conjRingEquiv_apply_eq_conj, Module.End.prodMap_pow] at hp
  simpa only [LinearEquiv.conjRingEquiv_apply_apply, LinearEquiv.conj_apply_apply,
    e.symm_apply_apply, LinearMap.prodMap_apply] using
    congrArg (fun a : Module.End K M ↦ a (e x)) hp

/-- **The generalized kernel of a conjugated product.** If `f` is nilpotent and `g` is injective,
the generalized kernel `⨆ n, ker (h ^ n)` of `h = e.conj (f.prodMap g)` is the image under `e` of
the first factor: it is the nilpotent summand of the Fitting decomposition of `h`. -/
theorem _root_.LinearEquiv.apply_mem_iSup_ker_pow_conj_prodMap_iff {M : Type*}
    [AddCommMonoid M] [Module K M] (e : (V × W) ≃ₗ[K] M) {f : Module.End K V}
    {g : Module.End K W} (hf : IsNilpotent f) (hg : Function.Injective g) (x : V × W) :
    e x ∈ ⨆ n, ker (e.conj (f.prodMap g) ^ n) ↔ x.2 = 0 := by
  rw [Submodule.mem_iSup_of_directed (fun n ↦ ker (e.conj (f.prodMap g) ^ n))
    (e.conj (f.prodMap g)).iterateKer.monotone.directed_le]
  simp only [mem_ker, e.pow_apply_conj_prodMap, LinearEquiv.map_eq_zero_iff, Prod.mk_eq_zero]
  refine ⟨fun ⟨n, _, hn⟩ ↦ ?_, fun hx ↦ ?_⟩
  · rw [FunLike.coe_pow_eq_iterate] at hn
    exact hg.iterate n (hn.trans (Function.iterate_fixed (map_zero g) n).symm)
  · obtain ⟨n, hn⟩ := hf
    exact ⟨n, by rw [hn, LinearMap.zero_apply], by rw [hx, map_zero]⟩

/-- **The stable range of a conjugated product.** If `f` is nilpotent and `g` is surjective, the
stable range `⨅ n, range (h ^ n)` of `h = e.conj (f.prodMap g)` is the image under `e` of the
second factor: it is the invertible summand of the Fitting decomposition of `h`. -/
theorem _root_.LinearEquiv.apply_mem_iInf_range_pow_conj_prodMap_iff {M : Type*}
    [AddCommMonoid M] [Module K M] (e : (V × W) ≃ₗ[K] M) {f : Module.End K V}
    {g : Module.End K W} (hf : IsNilpotent f) (hg : Function.Surjective g) (x : V × W) :
    e x ∈ ⨅ n, range (e.conj (f.prodMap g) ^ n) ↔ x.1 = 0 := by
  simp only [Submodule.mem_iInf, mem_range]
  refine ⟨fun hx ↦ ?_, fun hx n ↦ ?_⟩
  · obtain ⟨n, hn⟩ := hf
    obtain ⟨y, hy⟩ := hx n
    obtain ⟨z, rfl⟩ := e.surjective y
    rw [e.pow_apply_conj_prodMap, e.injective.eq_iff] at hy
    rw [← hy, hn, LinearMap.zero_apply]
  · obtain ⟨w, hw⟩ : ∃ w, (g ^ n) w = x.2 := by
      rw [FunLike.coe_pow_eq_iterate]
      exact hg.iterate n x.2
    refine ⟨e (0, w), ?_⟩
    rw [e.pow_apply_conj_prodMap, map_zero, hw, ← hx]

/-- Evaluating a polynomial at a componentwise product of endomorphisms is the componentwise
product of the evaluations. -/
theorem _root_.Module.End.aeval_prodMap (f : Module.End K V) (g : Module.End K W) (p : K[X]) :
    aeval (f.prodMap g) p = (aeval f p).prodMap (aeval g p) := by
  have h : aeval (f.prodMap g) =
      (LinearMap.prodMapAlgHom K V W).comp ((aeval f).prod (aeval g)) := by
    ext <;> simp
  exact DFunLike.congr_fun h p

section Extension

variable {M : Type*} [AddCommMonoid M] [Module K M]

/-- **The block form of the extensions of an endomorphism.** Let `e` identify `V × W` with `M`. The
endomorphisms of `M` that extend an endomorphism `a` of the summand `V` correspond to their
remaining blocks, `W → V` and `W → W`: the pair `b` gives the conjugate by `e` of the block upper
triangular endomorphism `a.blockTriangular b.2 b.1`. -/
def _root_.LinearEquiv.endExtensionEquiv (e : (V × W) ≃ₗ[K] M) (a : Module.End K V) :
    ((W →ₗ[K] V) × Module.End K W) ≃
      {g : Module.End K M // g ∘ₗ e.toLinearMap ∘ₗ inl K V W =
        (e.toLinearMap ∘ₗ inl K V W) ∘ₗ a} where
  toFun b := ⟨e.conj (a.blockTriangular b.2 b.1), by ext; simp⟩
  invFun g := (fst K V W ∘ₗ e.symm.conj g.val ∘ₗ inr K V W,
    snd K V W ∘ₗ e.symm.conj g.val ∘ₗ inr K V W)
  left_inv b := by ext <;> simp
  right_inv g := by
    refine Subtype.ext (e.symm.conj.injective ?_)
    ext x
    · simpa [Prod.mk_zero_zero] using congr((e.symm ($(g.property) x)).1).symm
    · simpa [Prod.mk_zero_zero] using congr((e.symm ($(g.property) x)).2).symm
    · simp
    · simp

/-- The endomorphism with blocks `b.1 : W → V` and `b.2 : W → W` that extends `a` sends `(x, y)` to
`(a x + b.1 y, b.2 y)`, in the coordinates given by `e`. -/
@[simp]
theorem _root_.LinearEquiv.endExtensionEquiv_apply_apply (e : (V × W) ≃ₗ[K] M)
    (a : Module.End K V) (b : (W →ₗ[K] V) × Module.End K W) (x : V × W) :
    (e.endExtensionEquiv a b).val (e x) = e (a x.1 + b.1 x.2, b.2 x.2) := by
  simp [LinearEquiv.endExtensionEquiv]

/-- The blocks of an endomorphism `g` that extends `a` are the two components of the restriction of
`g` to the summand `W`, in the coordinates given by `e`. -/
@[simp]
theorem _root_.LinearEquiv.endExtensionEquiv_symm_apply (e : (V × W) ≃ₗ[K] M)
    (a : Module.End K V) (g : {g : Module.End K M // g ∘ₗ e.toLinearMap ∘ₗ inl K V W =
      (e.toLinearMap ∘ₗ inl K V W) ∘ₗ a}) :
    (e.endExtensionEquiv a).symm g = (fst K V W ∘ₗ e.symm.conj g.val ∘ₗ inr K V W,
      snd K V W ∘ₗ e.symm.conj g.val ∘ₗ inr K V W) :=
  (rfl)

end Extension

end CommSemiring

section CommRing

variable {K : Type u} {V : Type v} {W : Type w}
variable [CommRing K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The `μ`-eigenspace of a componentwise product of endomorphisms is the product of the
`μ`-eigenspaces of the factors. -/
theorem _root_.Module.End.eigenspace_prodMap (f : Module.End K V) (g : Module.End K W) (μ : K) :
    Module.End.eigenspace (f.prodMap g) μ =
      (Module.End.eigenspace f μ).prod (Module.End.eigenspace g μ) := by
  rw [Module.End.eigenspace_def, Module.End.eigenspace_def, Module.End.eigenspace_def,
    ← LinearMap.ker_prodMap]
  congr 1

/-- The generalized `μ`-eigenspace of a componentwise product of endomorphisms is the product of
the generalized `μ`-eigenspaces of the factors. -/
theorem _root_.Module.End.genEigenspace_prodMap (f : Module.End K V) (g : Module.End K W) (μ : K)
    (k : ℕ∞) :
    Module.End.genEigenspace (f.prodMap g) μ k =
      (Module.End.genEigenspace f μ k).prod (Module.End.genEigenspace g μ k) := by
  have hsub : f.prodMap g - μ • (1 : Module.End K (V × W)) =
      (f - μ • (1 : Module.End K V)).prodMap (g - μ • (1 : Module.End K W)) := by
    ext <;> simp
  have hpow (l : ℕ) : (f.prodMap g - μ • (1 : Module.End K (V × W))) ^ l =
      ((f - μ • (1 : Module.End K V)) ^ l).prodMap ((g - μ • (1 : Module.End K W)) ^ l) := by
    rw [hsub, Module.End.prodMap_pow]
  ext ⟨x, y⟩
  simp only [Submodule.mem_prod, Module.End.mem_genEigenspace, LinearMap.mem_ker, hpow,
    LinearMap.prodMap_apply, Prod.mk_eq_zero]
  refine ⟨fun ⟨l, hl, hx, hy⟩ ↦ ⟨⟨l, hl, hx⟩, ⟨l, hl, hy⟩⟩, ?_⟩
  rintro ⟨⟨l₁, hl₁, hx⟩, ⟨l₂, hl₂, hy⟩⟩
  refine ⟨max l₁ l₂, ?_, ?_, ?_⟩
  · exact_mod_cast max_le hl₁ hl₂
  · exact (f - μ • (1 : Module.End K V)).iterateKer.monotone (le_max_left l₁ l₂) hx
  · exact (g - μ • (1 : Module.End K W)).iterateKer.monotone (le_max_right l₁ l₂) hy

/-- The span of the maximal generalized eigenspaces of `f.prodMap g` is the product of the spans
of the maximal generalized eigenspaces of `f` and `g`. -/
theorem _root_.Module.End.iSup_maxGenEigenspace_prodMap (f : Module.End K V) (g : Module.End K W) :
    ⨆ μ, Module.End.maxGenEigenspace (f.prodMap g) μ =
      (⨆ μ, Module.End.maxGenEigenspace f μ).prod (⨆ μ, Module.End.maxGenEigenspace g μ) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun μ ↦ ?_
    rw [Module.End.maxGenEigenspace, Module.End.genEigenspace_prodMap]
    exact Submodule.prod_mono (le_iSup f.maxGenEigenspace μ) (le_iSup g.maxGenEigenspace μ)
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hmem {μ : K} {u : V} {v : W} (hu : u ∈ Module.End.maxGenEigenspace f μ)
        (hv : v ∈ Module.End.maxGenEigenspace g μ) :
        (u, v) ∈ ⨆ ν, Module.End.maxGenEigenspace (f.prodMap g) ν :=
      Submodule.mem_iSup_of_mem μ <| by
        rw [Module.End.maxGenEigenspace, Module.End.genEigenspace_prodMap]
        exact ⟨hu, hv⟩
    have h1 : (⨆ μ, Module.End.maxGenEigenspace f μ).map (inl K V W) ≤
        ⨆ μ, Module.End.maxGenEigenspace (f.prodMap g) μ :=
      Submodule.map_le_iff_le_comap.mpr (iSup_le fun μ u hu ↦ hmem hu (zero_mem _))
    have h2 : (⨆ μ, Module.End.maxGenEigenspace g μ).map (inr K V W) ≤
        ⨆ μ, Module.End.maxGenEigenspace (f.prodMap g) μ :=
      Submodule.map_le_iff_le_comap.mpr (iSup_le fun μ v hv ↦ hmem (zero_mem _) hv)
    simpa using Submodule.add_mem _ (h1 (Submodule.mem_map_of_mem hx))
      (h2 (Submodule.mem_map_of_mem hy))

/-- The componentwise product of two semisimple endomorphisms is semisimple. -/
theorem _root_.Module.End.IsSemisimple.prodMap {f : Module.End K V} {g : Module.End K W}
    (hf : f.IsSemisimple) (hg : g.IsSemisimple) :
    Module.End.IsSemisimple (f.prodMap g) := by
  rw [Module.End.IsSemisimple] at hf hg ⊢
  let _ : IsSemisimpleModule K[X] (Module.AEval' f) := hf
  let _ : IsSemisimpleModule K[X] (Module.AEval' g) := hg
  have hprod : IsSemisimpleModule K[X] (Module.AEval' f × Module.AEval' g) := inferInstance
  let E : Module.AEval' (f.prodMap g) ≃ₗ[K[X]]
      Module.AEval' f × Module.AEval' g := {
    toFun x := (x.1, x.2)
    invFun x := (x.1, x.2)
    left_inv _ := rfl
    right_inv _ := rfl
    map_add' _ _ := rfl
    map_smul' p x := by
      -- Unfold the two `AEval` scalar actions to compare their underlying endomorphisms.
      apply Prod.ext
      · change ((aeval (f.prodMap g) p) x).1 = (aeval f p) x.1
        rw [Module.End.aeval_prodMap]
        rfl
      · change ((aeval (f.prodMap g) p) x).2 = (aeval g p) x.2
        rw [Module.End.aeval_prodMap]
        rfl
  }
  let _ := hprod
  exact IsSemisimpleModule.congr E

/-- If `f` and `g` have coprime minimal polynomials, the endomorphisms of `V × W` commuting with
`f × g` are the componentwise products `a × b` with `a` commuting with `f` and `b` commuting with
`g`. -/
theorem _root_.Module.End.commute_prodMap_iff_of_isCoprime {f : Module.End K V}
    {g : Module.End K W} (hc : IsCoprime (minpoly K f) (minpoly K g)) {h : Module.End K (V × W)} :
    Commute h (f.prodMap g) ↔ ∃ a b, Commute a f ∧ Commute b g ∧ h = a.prodMap b := by
  refine ⟨fun hh ↦ ?_, ?_⟩
  · have key : ∀ p : V × W, h (f p.1, g p.2) = (f (h p).1, g (h p).2) := fun p ↦
      LinearMap.congr_fun hh.eq p
    -- The two off-diagonal blocks of `h` intertwine `f` and `g`, so they vanish.
    have h₁ : (snd K V W).comp (h.comp (inl K V W)) = 0 :=
      Module.End.eq_zero_of_comp_eq_of_isCoprime_minpoly (LinearMap.ext fun x ↦ by
        simpa using (congrArg Prod.snd (key (x, 0))).symm) hc
    have h₂ : (fst K V W).comp (h.comp (inr K V W)) = 0 :=
      Module.End.eq_zero_of_comp_eq_of_isCoprime_minpoly (LinearMap.ext fun y ↦ by
        simpa using (congrArg Prod.fst (key (0, y))).symm) hc.symm
    refine ⟨(fst K V W).comp (h.comp (inl K V W)), (snd K V W).comp (h.comp (inr K V W)),
      LinearMap.ext fun x ↦ ?_, LinearMap.ext fun y ↦ ?_, LinearMap.prod_ext ?_ ?_⟩
    · simpa using congrArg Prod.fst (key (x, 0))
    · simpa using congrArg Prod.snd (key (0, y))
    · refine LinearMap.ext fun x ↦ Prod.ext (by simp) ?_
      simpa [Prod.mk_zero_zero] using LinearMap.congr_fun h₁ x
    · refine LinearMap.ext fun y ↦ Prod.ext ?_ (by simp)
      simpa [Prod.mk_zero_zero] using LinearMap.congr_fun h₂ y
  · rintro ⟨a, b, ha, hb, rfl⟩
    rw [Commute, SemiconjBy, LinearMap.prodMap_mul, LinearMap.prodMap_mul, ha.eq, hb.eq]

end CommRing

section Field

variable {K : Type u} {V : Type v} {W : Type w}
variable [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- If the minimal polynomials of `f` and `g` are both coprime to `p`, so is the minimal polynomial
of `f × g`, since it divides the product of the two. This supplies the coprimality hypothesis of
`Module.End.commute_prodMap_iff_of_isCoprime` for iterated products. -/
theorem _root_.Module.End.isCoprime_minpoly_prodMap {f : Module.End K V} {g : Module.End K W}
    {p : K[X]} (hf : IsCoprime (minpoly K f) p) (hg : IsCoprime (minpoly K g) p) :
    IsCoprime (minpoly K (f.prodMap g)) p :=
  (hf.mul_left hg).of_isCoprime_of_dvd_left <| minpoly.dvd K _ <| by
    simp [Module.End.aeval_prodMap]

end Field

end

end TauCeti
