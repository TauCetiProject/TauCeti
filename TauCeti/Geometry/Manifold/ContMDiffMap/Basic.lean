/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Basic lemmas on bundled `C^n` maps

This file evaluates Mathlib's basic bundled `C^n` maps (`ContMDiffMap.id`, `ContMDiffMap.const`,
`ContMDiffMap.fst`, `ContMDiffMap.snd`, and `ContMDiffMap.prodMk`) pointwise, recovers a map into a
product as the pair of its components (`ContMDiffMap.prodMk_fst_comp_snd_comp`), and defines the
`C^n` function `e^{t f}` of a real `C^n` function `f` (`ContMDiffMap.expMul`), with inverse
`e^{-t f}` (`ContMDiffMap.expMul_mul_expMul_neg`). A continuous map is a `C⁰` map
(`ContMDiffMap.ofContinuous`), with the order written as the cast of the natural number `0`, and a
`C^n` map between normed spaces is a bundled `C^n` map (`ContMDiffMap.ofContDiff`). A family of maps
is bundled at the indices where its members are `C^n`
(`ContMDiffMap.exists_forall_coe_eq_of_contMDiff`). For `n ≠ 0`,
the derivative of a composite of bundled `C^n` maps is the composite of their derivatives
(`ContMDiffMap.mfderiv_comp`, and `ContMDiffMap.mvfderiv_comp` for a composite with values in a
normed space).
-/

public section

open scoped Manifold

namespace ContMDiffMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners 𝕜 F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {n : WithTop ℕ∞}

/-- The identity `C^n` map coerces to `id`. -/
@[simp]
theorem coe_id : ⇑(ContMDiffMap.id : C^n⟮I, M; I, M⟯) = _root_.id :=
  rfl

/-- The identity `C^n` map evaluates to the identity at every point. -/
@[simp, grind =]
theorem id_apply (x : M) : (ContMDiffMap.id : C^n⟮I, M; I, M⟯) x = x :=
  rfl

/-- The composition of bundled `C^n` maps coerces to function composition. -/
@[simp]
theorem coe_comp (g : C^n⟮I', M'; J, N⟯) (f : C^n⟮I, M; I', M'⟯) :
    ⇑(g.comp f) = g ∘ f :=
  funext (g.comp_apply f)

/-- The constant `C^n` map with value `y` takes the value `y` at every point. -/
@[simp, grind =]
theorem const_apply (y : M') (x : M) : (const y : C^n⟮I, M; I', M'⟯) x = y :=
  rfl

/-- The first projection `C^n` map coerces to `Prod.fst`. -/
-- Not `simp`: the coercion also occurs inside the types of pullback bundles `⇑fst *ᵖ E`, whose
-- instances are stated for the bundled map; `fst_apply` is the simp lemma.
theorem coe_fst : ⇑(fst : C^n⟮I.prod I', M × M'; I, M⟯) = Prod.fst :=
  rfl

/-- The first projection `C^n` map evaluates to `Prod.fst`. -/
@[simp, grind =]
theorem fst_apply (p : M × M') : (fst : C^n⟮I.prod I', M × M'; I, M⟯) p = p.1 :=
  rfl

/-- The second projection `C^n` map coerces to `Prod.snd`. -/
-- Not `simp`: the coercion also occurs inside the types of pullback bundles `⇑snd *ᵖ E`, whose
-- instances are stated for the bundled map; `snd_apply` is the simp lemma.
theorem coe_snd : ⇑(snd : C^n⟮I.prod I', M × M'; I', M'⟯) = Prod.snd :=
  rfl

/-- The second projection `C^n` map evaluates to `Prod.snd`. -/
@[simp, grind =]
theorem snd_apply (p : M × M') : (snd : C^n⟮I.prod I', M × M'; I', M'⟯) p = p.2 :=
  rfl

/-- The product of two `C^n` maps coerces to the function `x ↦ (f x, g x)`. -/
@[simp]
theorem coe_prodMk (f : C^n⟮J, N; I, M⟯) (g : C^n⟮J, N; I', M'⟯) :
    ⇑(f.prodMk g) = fun x ↦ (f x, g x) :=
  rfl

/-- The product of two `C^n` maps evaluates to the pair of their values. -/
@[simp, grind =]
theorem prodMk_apply (f : C^n⟮J, N; I, M⟯) (g : C^n⟮J, N; I', M'⟯) (x : N) :
    f.prodMk g x = (f x, g x) :=
  rfl

/-- A `C^n` map into a product is the pair of its two components. -/
@[simp]
theorem prodMk_fst_comp_snd_comp (u : C^n⟮J, N; I.prod I', M × M'⟯) :
    (fst.comp u).prodMk (snd.comp u) = u :=
  ext fun _ ↦ rfl

/-- A continuous map as a `C⁰` map, with the order written as the cast of the natural number `0`,
the form in which `TauCeti.CompactChartAtlas.CkHolderSpace 0` asks for it. -/
def ofContinuous (f : M → M') (hf : Continuous f) : C^(0 : ℕ)⟮I, M; I', M'⟯ :=
  ⟨f, by
    rw [Nat.cast_zero]
    exact contMDiff_zero_iff.mpr hf⟩

@[simp]
theorem coe_ofContinuous (f : M → M') (hf : Continuous f) :
    ⇑(ofContinuous (I := I) (I' := I') f hf) = f :=
  (rfl)

/-- A `C^n` map between normed spaces, as a `C^n` map for their model structures. -/
def ofContDiff (f : E → E') (hf : ContDiff 𝕜 n f) : C^n⟮𝓘(𝕜, E), E; 𝓘(𝕜, E'), E'⟯ :=
  ⟨f, hf.contMDiff⟩

@[simp]
theorem coe_ofContDiff (f : E → E') (hf : ContDiff 𝕜 n f) : ⇑(ofContDiff f hf) = f :=
  (rfl)

/-- **Bundling a family of maps where its members are `C^n`.** For every family `f` of maps there is
a family `V` of bundled `C^n` maps with `V i = f i` at every index `i` for which `f i` is `C^n`. -/
theorem exists_forall_coe_eq_of_contMDiff {ι : Type*} (f : ι → M → M') :
    ∃ V : ι → C^n⟮I, M; I', M'⟯, ∀ i, ContMDiff I I' n (f i) → ⇑(V i) = f i := by
  have key (i : ι) : ∃ v : C^n⟮I, M; I', M'⟯, ContMDiff I I' n (f i) → ⇑v = f i := by
    by_cases hi : ContMDiff I I' n (f i)
    · exact ⟨⟨f i, hi⟩, fun _ ↦ rfl⟩
    · -- A map which is not `C^n` has a value, and the constant map with this value is `C^n`.
      obtain ⟨x, -⟩ := not_forall.1 hi
      exact ⟨ContMDiffMap.const (f i x), fun h ↦ absurd h hi⟩
  choose V hV using key
  exact ⟨V, hV⟩

/-- **The chain rule** for bundled `C^n` maps with `n ≠ 0`: `D (g ∘ f)(x) = D g(f x) ∘ D f(x)`. -/
theorem mfderiv_comp (hn : n ≠ 0) (g : C^n⟮I', M'; J, N⟯) (f : C^n⟮I, M; I', M'⟯) (x : M) :
    mfderiv I J (g.comp f) x = (mfderiv I' J g (f x)).comp (mfderiv I I' f x) := by
  rw [coe_comp]
  exact _root_.mfderiv_comp x (g.contMDiff.mdifferentiableAt hn) (f.contMDiff.mdifferentiableAt hn)

/-- **The chain rule** for the differential of a vector-valued bundled `C^n` map with `n ≠ 0`,
composed with a bundled `C^n` map: `d (g ∘ f)(x) = dg(f x) ∘ D f(x)`. -/
theorem mvfderiv_comp (hn : n ≠ 0) (g : C^n⟮I', M'; 𝓘(𝕜, F), F⟯) (f : C^n⟮I, M; I', M'⟯) (x : M) :
    mvfderiv I (g.comp f) x = (mvfderiv I' g (f x)).comp (mfderiv I I' f x) := by
  rw [coe_comp]
  exact _root_.mvfderiv_comp x (g.contMDiff.mdifferentiableAt hn) (f.contMDiff.mdifferentiableAt hn)

section Exp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : WithTop ℕ∞}

/-- The `C^n` function `e^{t f}` of a real `C^n` function `f`. -/
noncomputable def expMul (f : C^n⟮I, M; ℝ⟯) (t : ℝ) : C^n⟮I, M; ℝ⟯ :=
  ⟨fun x ↦ Real.exp (t * f x),
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).comp_contMDiff f.contMDiff :)⟩

/-- The value of `e^{t f}` at `x` is `Real.exp (t * f x)`. -/
@[simp]
theorem expMul_apply (f : C^n⟮I, M; ℝ⟯) (t : ℝ) (x : M) :
    expMul f t x = Real.exp (t * f x) :=
  (rfl)

/-- `e^{t f} e^{-t f} = 1`. -/
theorem expMul_mul_expMul_neg (f : C^n⟮I, M; ℝ⟯) (t : ℝ) (x : M) :
    expMul f t x * expMul f (-t) x = 1 := by
  rw [expMul_apply, expMul_apply, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]

end Exp

end ContMDiffMap
