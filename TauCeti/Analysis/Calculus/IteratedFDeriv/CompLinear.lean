/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Calculus.FDeriv.Comp

/-!
# Iterated derivatives of compositions with linear and affine maps

If `f` is `C^k` at `g x` for a continuous affine map `g`, then
`ContinuousAffineMap.iteratedFDeriv_comp_right` computes the `k`-th derivative of
`f ∘ g` at `x` from that of `f` at `g x` by applying `g.contLinear` to each argument.
This transports higher-derivative bounds, such as self-concordance, under affine substitution.

Precomposing a function with a continuous linear map `g` multiplies the norm of its `i`-th
iterated derivative by at most `‖g‖ ^ i`. This is the norm form of Mathlib's
`ContinuousLinearMap.iteratedFDeriv_comp_right`; for a linear isometry equivalence the norm is
preserved (`LinearIsometryEquiv.norm_iteratedFDeriv_comp_right`).

For a continuous linear map `g` with a continuous linear right inverse `s`, no differentiability of
the function is needed: precomposition with `g` acts on the iterated derivatives by precomposition
in every slot (`ContinuousLinearMap.iteratedFDeriv_comp_right_of_rightInverse`). Precomposing that
in every slot with `s` recovers the original derivative, so Mathlib's bound
`ContinuousMultilinearMap.norm_compContinuousLinearMap_le`, applied with `g` and with `s`, bounds
each of the two norms by the other times `‖g‖ ^ i` or `‖s‖ ^ i`. When `g` and `s` both have norm at
most one the norms agree (`ContinuousLinearMap.norm_iteratedFDeriv_comp_right_of_rightInverse`).
The projections of a product and the inclusions of its factors are such a pair, so reading a
function on one factor of a product preserves the norms of its iterated derivatives
(`Prod.norm_iteratedFDeriv_comp_fst`, `Prod.norm_iteratedFDeriv_comp_snd`).

For a function of one variable, postcomposition with a continuous linear map commutes with the
iterated derivative `iteratedDeriv`. This is the one-variable form of Mathlib's
`ContinuousLinearMap.iteratedFDeriv_comp_left`, used for instance to test identities between
iterated derivatives of vector-valued functions against continuous linear functionals.
For a continuous linear equivalence no differentiability of the function is needed
(`ContinuousLinearEquiv.iteratedDeriv_comp_left`).

A continuous linear map itself has vanishing iterated derivatives of every order at least two
(`ContinuousLinearMap.iteratedFDeriv_add_two`), and its iterated derivatives of positive order have
norm at most its own norm (`ContinuousLinearMap.norm_iteratedFDeriv_le_norm`). In particular the
projections of a product have iterated derivatives of positive order of norm at most one
(`TauCeti.norm_iteratedFDeriv_fst_le_one`, `TauCeti.norm_iteratedFDeriv_snd_le_one`).

The `k`-th derivative of a finite sum `x ↦ ∑ l ∈ u, A l (g l x)` of postcompositions with
continuous linear maps is bounded pointwise by `∑ l ∈ u, ‖A l‖ ‖Dᵏ g l x‖`
(`TauCeti.norm_iteratedFDeriv_sum_comp_left_le`).

A covector field `L : E → E →L[𝕜] F`, read on a product `E × G` as the field of one-forms
`w ↦ L w.1 ∘ pr₁`, is `Cⁿ` when `L` is (`TauCeti.contDiff_ofSubsingleton_comp_fst`), and its
iterated derivatives have norm at most those of `L`
(`TauCeti.norm_iteratedFDeriv_ofSubsingleton_comp_fst_le`), since precomposition with `pr₁` has
norm at most one.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {n : WithTop ℕ∞}

/-- Precomposition with a continuous linear map `g` multiplies the norm of the `i`-th iterated
derivative by at most `‖g‖ ^ i`. -/
theorem norm_iteratedFDeriv_comp_right_le (g : G →L[𝕜] E) {f : E → F} (hf : ContDiff 𝕜 n f)
    (x : G) {i : ℕ} (hi : i ≤ n) :
    ‖iteratedFDeriv 𝕜 i (f ∘ g) x‖ ≤ ‖iteratedFDeriv 𝕜 i f (g x)‖ * ‖g‖ ^ i := by
  rw [g.iteratedFDeriv_comp_right hf x hi]
  exact ((iteratedFDeriv 𝕜 i f (g x)).norm_compContinuousLinearMap_le _).trans_eq
    (by rw [Fin.prod_const])

/-- **Iterated derivatives under precomposition with a split surjection.** If a continuous linear
map `g` has a continuous linear right inverse `s`, the `i`-th derivative of `f ∘ g` at `x` is the
`i`-th derivative of `f` at `g x` precomposed with `g` in every slot. Unlike
`ContinuousLinearMap.iteratedFDeriv_comp_right`, no differentiability of `f` is needed; the
case of a continuous linear equivalence is `ContinuousLinearEquiv.iteratedFDeriv_comp_right`. -/
theorem iteratedFDeriv_comp_right_of_rightInverse (g : G →L[𝕜] E) (s : E →L[𝕜] G)
    (hgs : Function.RightInverse s g) (f : E → F) (x : G) {i : ℕ} :
    iteratedFDeriv 𝕜 i (f ∘ g) x =
      (iteratedFDeriv 𝕜 i f (g x)).compContinuousLinearMap fun _ ↦ g := by
  induction i generalizing x with
  | zero =>
    ext _
    simp [iteratedFDeriv_zero_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  | succ i ih =>
    let Φ := ContinuousMultilinearMap.compContinuousLinearMapL (F := F) (fun _ : Fin i ↦ g)
    let Ψ := ContinuousMultilinearMap.compContinuousLinearMapL (F := F) (fun _ : Fin i ↦ s)
    have hΨΦ : Function.LeftInverse Ψ Φ := fun M ↦ by
      ext m
      simp [Φ, Ψ, hgs _]
    have h1 : iteratedFDeriv 𝕜 i (f ∘ g) = Φ ∘ (iteratedFDeriv 𝕜 i f ∘ g) := by
      funext y
      simp [Φ, ih]
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, h1,
      fderiv_comp_left_of_leftInverse Φ Ψ hΨΦ, fderiv_comp_right_of_rightInverse g s hgs,
      iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    ext m
    simp [Φ]
    -- the remaining tuples `g ∘ Fin.tail m` and `Fin.tail (g ∘ m)` agree by definition of
    -- `Fin.tail`
    rfl

/-- Precomposition with a continuous linear map `g` that has a continuous linear right inverse
multiplies the norm of the `i`-th iterated derivative by at most `‖g‖ ^ i`, with no
differentiability assumption. -/
theorem norm_iteratedFDeriv_comp_right_le_of_rightInverse (g : G →L[𝕜] E) (s : E →L[𝕜] G)
    (hgs : Function.RightInverse s g) (f : E → F) (x : G) (i : ℕ) :
    ‖iteratedFDeriv 𝕜 i (f ∘ g) x‖ ≤ ‖iteratedFDeriv 𝕜 i f (g x)‖ * ‖g‖ ^ i := by
  rw [g.iteratedFDeriv_comp_right_of_rightInverse s hgs f x]
  exact ((iteratedFDeriv 𝕜 i f (g x)).norm_compContinuousLinearMap_le _).trans_eq
    (by rw [Fin.prod_const])

/-- If a continuous linear map `g` has a continuous linear right inverse `s`, the norm of the
`i`-th iterated derivative of `f` at `g x` is at most that of `f ∘ g` at `x` times `‖s‖ ^ i`, with
no differentiability assumption. -/
theorem norm_iteratedFDeriv_le_norm_comp_right_mul_of_rightInverse (g : G →L[𝕜] E)
    (s : E →L[𝕜] G) (hgs : Function.RightInverse s g) (f : E → F) (x : G) (i : ℕ) :
    ‖iteratedFDeriv 𝕜 i f (g x)‖ ≤ ‖iteratedFDeriv 𝕜 i (f ∘ g) x‖ * ‖s‖ ^ i := by
  rw [g.iteratedFDeriv_comp_right_of_rightInverse s hgs f x]
  set M := iteratedFDeriv 𝕜 i f (g x)
  -- precomposing with `s` in every slot recovers `M`, since `g ∘ s = id`
  calc ‖M‖ = ‖(M.compContinuousLinearMap fun _ ↦ g).compContinuousLinearMap fun _ ↦ s‖ := by
        congr 1
        ext m
        simp [hgs _]
    _ ≤ _ := ((M.compContinuousLinearMap _).norm_compContinuousLinearMap_le _).trans_eq
        (by rw [Fin.prod_const])

/-- Precomposition with a continuous linear map `g` of norm at most one that has a continuous
linear right inverse `s` of norm at most one preserves the norm of the `i`-th iterated derivative,
with no differentiability assumption. -/
theorem norm_iteratedFDeriv_comp_right_of_rightInverse (g : G →L[𝕜] E) (s : E →L[𝕜] G)
    (hgs : Function.RightInverse s g) (hg : ‖g‖ ≤ 1) (hs : ‖s‖ ≤ 1) (f : E → F) (x : G)
    (i : ℕ) : ‖iteratedFDeriv 𝕜 i (f ∘ g) x‖ = ‖iteratedFDeriv 𝕜 i f (g x)‖ :=
  le_antisymm
    ((g.norm_iteratedFDeriv_comp_right_le_of_rightInverse s hgs f x i).trans
      (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hg)))
    ((g.norm_iteratedFDeriv_le_norm_comp_right_mul_of_rightInverse s hgs f x i).trans
      (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hs)))

/-- Postcomposition with a continuous linear map `g` commutes with the `i`-th iterated derivative
of a function of one variable that is `C^i` at the point. -/
theorem iteratedDeriv_comp_left (g : F →L[𝕜] G) {f : 𝕜 → F} {x : 𝕜} (hf : ContDiffAt 𝕜 n f x)
    {i : ℕ} (hi : i ≤ n) : iteratedDeriv i (g ∘ f) x = g (iteratedDeriv i f x) := by
  simp [iteratedDeriv_eq_iteratedFDeriv, g.iteratedFDeriv_comp_left hf hi]

/-- A continuous linear map has vanishing iterated derivatives of every order at least two. -/
@[simp]
theorem iteratedFDeriv_add_two (g : E →L[𝕜] F) (j : ℕ) (x : E) :
    iteratedFDeriv 𝕜 (j + 2) g x = 0 := by
  rw [← norm_eq_zero, ← norm_iteratedFDeriv_fderiv]
  have h : fderiv 𝕜 g = fun _ ↦ g := funext fun _ ↦ g.fderiv
  rw [h, iteratedFDeriv_succ_const]
  simp

/-- A continuous linear map `g` has iterated derivatives of every positive order of norm at most
`‖g‖`. -/
theorem norm_iteratedFDeriv_le_norm (g : E →L[𝕜] F) {k : ℕ} (hk : 1 ≤ k) (x : E) :
    ‖iteratedFDeriv 𝕜 k g x‖ ≤ ‖g‖ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rcases j with _ | j
  · rw [norm_iteratedFDeriv_one, g.fderiv]
  · rw [g.iteratedFDeriv_add_two, norm_zero]
    exact norm_nonneg g

end ContinuousLinearMap

/-- Postcomposition with a continuous linear equivalence `L` commutes with the `n`-th iterated
derivative of a function of one variable. Unlike `ContinuousLinearMap.iteratedDeriv_comp_left`,
no differentiability of `f` is needed. -/
theorem ContinuousLinearEquiv.iteratedDeriv_comp_left {𝕜 F G : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] (L : F ≃L[𝕜] G) (f : 𝕜 → F) (x : 𝕜) (n : ℕ) :
    iteratedDeriv n (L ∘ f) x = L (iteratedDeriv n f x) := by
  simp [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_left]

section

open Set

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- At a point where `f` is `C^n`, the derivative of its affine precomposition of order `k ≤ n`
is the derivative of `f` pulled back in each argument by the linear part. -/
theorem ContinuousAffineMap.iteratedFDeriv_comp_right (g : E →ᴬ[𝕜] F) {f : F → G}
    {x : E} {n : WithTop ℕ∞} (hf : ContDiffAt 𝕜 n f (g x)) {k : ℕ} (hk : k ≤ n) :
    iteratedFDeriv 𝕜 k (f ∘ g) x =
      (iteratedFDeriv 𝕜 k f (g x)).compContinuousLinearMap (fun _ ↦ g.contLinear) := by
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn hk (by simp)
  obtain ⟨s, hsu, hs, hx⟩ := mem_nhds_iff.mp hu
  have hopen : IsOpen (g ⁻¹' s) := hs.preimage g.continuous
  have h := ((hfu.mono hsu).ftaylorSeriesWithin hs.uniqueDiffOn).comp_continuousAffineMap g
  rw [← iteratedFDerivWithin_of_isOpen k hopen hx, ← iteratedFDerivWithin_of_isOpen k hs hx]
  exact (h.eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl hopen.uniqueDiffOn hx).symm

end

namespace Prod

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Reading a function on the first factor of a product preserves the norms of its iterated
derivatives. -/
@[simp]
theorem norm_iteratedFDeriv_comp_fst {f : E → F} (p : E × G) {i : ℕ} :
    ‖iteratedFDeriv 𝕜 i (f ∘ Prod.fst) p‖ = ‖iteratedFDeriv 𝕜 i f p.1‖ :=
  (ContinuousLinearMap.fst 𝕜 E G).norm_iteratedFDeriv_comp_right_of_rightInverse
    (ContinuousLinearMap.inl 𝕜 E G) (fun _ ↦ by simp) (ContinuousLinearMap.norm_fst_le 𝕜 E G)
    (ContinuousLinearMap.norm_inl_le_one 𝕜 E G) f p i

/-- Reading a function on the second factor of a product preserves the norms of its iterated
derivatives. -/
@[simp]
theorem norm_iteratedFDeriv_comp_snd {f : G → F} (p : E × G) {i : ℕ} :
    ‖iteratedFDeriv 𝕜 i (f ∘ Prod.snd) p‖ = ‖iteratedFDeriv 𝕜 i f p.2‖ :=
  (ContinuousLinearMap.snd 𝕜 E G).norm_iteratedFDeriv_comp_right_of_rightInverse
    (ContinuousLinearMap.inr 𝕜 E G) (fun _ ↦ by simp) (ContinuousLinearMap.norm_snd_le 𝕜 E G)
    (ContinuousLinearMap.norm_inr_le_one 𝕜 E G) f p i

end Prod

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {n : WithTop ℕ∞}

/-- The first projection of a product has iterated derivatives of every positive order of norm at
most one. -/
theorem norm_iteratedFDeriv_fst_le_one {k : ℕ} (hk : 1 ≤ k) (p : E × G) :
    ‖iteratedFDeriv 𝕜 k (Prod.fst : E × G → E) p‖ ≤ 1 := by
  have h := (ContinuousLinearMap.fst 𝕜 E G).norm_iteratedFDeriv_le_norm hk p
  rw [ContinuousLinearMap.coe_fst'] at h
  exact h.trans (ContinuousLinearMap.norm_fst_le 𝕜 E G)

/-- The second projection of a product has iterated derivatives of every positive order of norm at
most one. -/
theorem norm_iteratedFDeriv_snd_le_one {k : ℕ} (hk : 1 ≤ k) (p : E × G) :
    ‖iteratedFDeriv 𝕜 k (Prod.snd : E × G → G) p‖ ≤ 1 := by
  have h := (ContinuousLinearMap.snd 𝕜 E G).norm_iteratedFDeriv_le_norm hk p
  rw [ContinuousLinearMap.coe_snd'] at h
  exact h.trans (ContinuousLinearMap.norm_snd_le 𝕜 E G)

/-- The `k`-th derivative of a finite sum `x ↦ ∑ l ∈ u, A l (g l x)` of postcompositions with
continuous linear maps is bounded at `x` by `∑ l ∈ u, ‖A l‖ ‖Dᵏ g l x‖`, when each `g l` is `Cᵏ`
at `x`. -/
theorem norm_iteratedFDeriv_sum_comp_left_le {ι : Type*} (u : Finset ι) (A : ι → F →L[𝕜] G)
    {g : ι → E → F} {x : E} {k : ℕ} (hg : ∀ l ∈ u, ContDiffAt 𝕜 k (g l) x) :
    ‖iteratedFDeriv 𝕜 k (fun x ↦ ∑ l ∈ u, A l (g l x)) x‖ ≤
      ∑ l ∈ u, ‖A l‖ * ‖iteratedFDeriv 𝕜 k (g l) x‖ := by
  have hc (l : ι) (hl : l ∈ u) : ContDiffAt 𝕜 k (fun x ↦ A l (g l x)) x :=
    (A l).contDiff.contDiffAt.comp x (hg l hl)
  rw [iteratedFDeriv_fun_sum_apply hc]
  exact (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun l hl ↦ (A l).norm_iteratedFDeriv_comp_left (hg l hl) le_rfl)

/-- A `Cⁿ` covector field `L` on `E`, read on `E × G` as the field of one-forms
`w ↦ L w.1 ∘ pr₁`, is `Cⁿ`. -/
theorem contDiff_ofSubsingleton_comp_fst {ι : Type*} [Fintype ι] [Subsingleton ι] (i : ι)
    {L : E → E →L[𝕜] F} (hL : ContDiff 𝕜 n L) :
    ContDiff 𝕜 n (fun w : E × G ↦ ContinuousAlternatingMap.ofSubsingleton 𝕜 (E × G) F i
      ((L w.1).comp (ContinuousLinearMap.fst 𝕜 E G))) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := 𝕜) (E := E × G) (F := F) i).contDiff.comp
    (((ContinuousLinearMap.compL 𝕜 (E × G) E F).flip
      (ContinuousLinearMap.fst 𝕜 E G)).contDiff.comp (hL.comp contDiff_fst))

/-- A covector field `L` on `E` that is `Cᵐ` at `z.1`, read on `E × G` as the field of one-forms
`w ↦ L w.1 ∘ pr₁`, has `m`-th iterated derivative at `z` of norm at most that of `L` at `z.1`. -/
theorem norm_iteratedFDeriv_ofSubsingleton_comp_fst_le {ι : Type*} [Fintype ι] [Subsingleton ι]
    (i : ι) {L : E → E →L[𝕜] F} {z : E × G} {m : ℕ} (hL : ContDiffAt 𝕜 m L z.1) :
    ‖iteratedFDeriv 𝕜 m (fun w : E × G ↦ ContinuousAlternatingMap.ofSubsingleton 𝕜 (E × G) F i
        ((L w.1).comp (ContinuousLinearMap.fst 𝕜 E G))) z‖ ≤
      ‖iteratedFDeriv 𝕜 m L z.1‖ := by
  -- The field is `ofSubsingletonLIE i ∘ Φ ∘ L ∘ pr₁` for the isometry `ofSubsingletonLIE i` and
  -- the precomposition `Φ K = K ∘ pr₁`, of norm at most one.
  let Φ : (E →L[𝕜] F) →L[𝕜] E × G →L[𝕜] F :=
    (ContinuousLinearMap.compL 𝕜 (E × G) E F).flip (ContinuousLinearMap.fst 𝕜 E G)
  have hΦ : ‖Φ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun K ↦ by
    rw [one_mul]
    exact (K.opNorm_comp_le _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le 𝕜 E G))
  have hfun : (fun w : E × G ↦ ContinuousAlternatingMap.ofSubsingleton 𝕜 (E × G) F i
      ((L w.1).comp (ContinuousLinearMap.fst 𝕜 E G))) =
      ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := 𝕜) i ∘ (Φ ∘ (L ∘ Prod.fst)) := by
    funext w
    simp [Φ]
  rw [hfun, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left]
  calc _ ≤ ‖Φ‖ * ‖iteratedFDeriv 𝕜 m (L ∘ Prod.fst) z‖ :=
        Φ.norm_iteratedFDeriv_comp_left (hL.comp z contDiffAt_fst) le_rfl
    _ ≤ 1 * ‖iteratedFDeriv 𝕜 m (L ∘ Prod.fst) z‖ := by gcongr
    _ = _ := by rw [one_mul, Prod.norm_iteratedFDeriv_comp_fst]

end TauCeti
