/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Smoothness of slices of a map on a product

If a map `H` on a product is smooth near every point of `s ×ˢ I`, then each of its slices
`H (·, t)` with `t ∈ I` is smooth on `s` (`TauCeti.contDiffOn_comp_prodMk_left`). For instance,
the time slices of a homotopy smooth near `s × [0, 1]` are smooth on `s`. Likewise, a field
`J z x` that is smooth near the graph of a map `u` smooth on `s` gives a map `z ↦ J z (u z)`
smooth on `s` (`TauCeti.contDiffOn_comp_graph`). The slices `(x, y) ↦ H ((p, x), y)` of a `Cⁿ`
family `H` on `(P × E) × G` at a fixed parameter `p` are `Cⁿ`
(`TauCeti.contDiff_comp_prodMap_prodMk_right`), and so are the uncurried slices `uncurry (H p)`
of a curried family `(p, x, y) ↦ H p x y` that is `Cⁿ` on `P × E × G`
(`TauCeti.contDiff_uncurry_apply`). A map that the slices `f p` of a jointly `Cⁿ` family equal
eventually along a nontrivial filter is `Cⁿ`
(`TauCeti.contDiff_of_contDiff_uncurry_of_eventually_eq`), and in particular every slice `f p` of a
jointly `Cⁿ` family is `Cⁿ` (`ContDiff.uncurry_left`), as is every time slice `t ↦ f t x`
(`ContDiff.uncurry_right`). A family `g t` that the slices
`f (p, t)` of a jointly `Cⁿ` family equal eventually in `p` is jointly `Cⁿ` in `(t, x)`
(`TauCeti.contDiff_uncurry_of_contDiff_uncurry_of_eventually_eq`), and a family `g t` that is the
slice `f (χ t)` along a `Cⁿ` map `χ` of a family `f` jointly `Cⁿ` on `U × G` is jointly `Cⁿ` in
`(t, y)` (`TauCeti.contDiff_uncurry_of_comp_eq`). A `Cⁿ` family
`(t, x) ↦ f t x` pulled back along the second projection, `((s, t), x) ↦ f t x`, is `Cⁿ`
(`ContDiff.uncurry_comp_snd`), and so are its reflection in time `(t, x) ↦ -f (-t) x`
(`ContDiff.uncurry_neg_comp_neg`) and its translate in time `(t, x) ↦ f (t + a) x`
(`ContDiff.uncurry_comp_add_right`). The spatial differential `(t, x) ↦ fderiv (f t) x` of a `Cⁿ`
family is jointly `Cᵐ` for `m + 1 ≤ n` (`ContDiff.uncurry_fderiv`).

The second and third derivatives of a product map `Prod.map g₁ g₂` act factorwise
(`TauCeti.fderiv_fderiv_prodMap` and `TauCeti.fderiv_fderiv_fderiv_prodMap_apply`).

A slice `f p` of a family `f : P → E → X` that is jointly `C^n` at `(p, x)` is `C^n` at `x`
(`ContDiffAt.uncurry_left`). Likewise `q ↦ f q x` is `C^n` at `p` (`ContDiffAt.uncurry_right`).
The same holds for the slice `(x, y) ↦ H ((p, x), y)` of a family `H` on
`(P × E) × G` that is `C^n` at `((p, x), y)` (`ContDiffAt.comp_prodMap_prodMk_right`). On sets,
the slice at `p` of a family that is `Cⁿ` on `W ×ˢ T` is `Cⁿ` on the slice of `W` times `T`
(`ContDiffOn.comp_prodMap_prodMk_right`), the slice `f p` at `p ∈ O` of a family `f : P → E → X`
that is `Cⁿ` on `O ×ˢ U` is `Cⁿ` on `U` (`ContDiffOn.uncurry_left`), and data that do not depend on
the parameter form a family that is as regular as they are (`ContDiffOn.comp_prodMap_snd`), as do
families that do not depend on a second parameter (`ContDiffOn.comp_prodMap_prodMap_fst`). For a
family that is `Cⁿ` over a set `O` of parameters, the members at `p ∈ O` are `Cⁿ`
(`ContDiffOn.contDiff_slice`), and over open sets the family is `Cⁿ` jointly at each point
(`ContDiffOn.contDiffAt_prod_prod_univ`).

For a family `F : P × E → X` smooth at `(p, x)`, the spatial differential
`(q, y) ↦ fderiv (F (q, ·)) y` is smooth jointly (`ContDiffAt.fderiv_slice`), smoothness persists
along a graph over the parameter (`ContDiffAt.eventually_contDiffAt_graph`), and the vertical part
of the derivative of a `C¹` map is continuous along a continuous graph
(`ContDiffAt.continuousAt_fderiv_comp_inr`). Along two continuous graphs meeting at `p`, the
values of a family `C¹` there differ near `p` by at most a multiple of the distance between the
graphs (`ContDiffAt.exists_eventually_norm_sub_le`).
The partial derivative in the second variable, applied to a fixed vector, is then `C^m` jointly
whenever `m + 1 ≤ n` (`ContDiffAt.fderiv_snd_apply`). Globally, `ContDiff.fderiv_slice` gives
joint `C^m` regularity of the spatial differential of a `C^n` family.

For a scalar factor, `ContDiffAt.contDiffAt_deriv_snd` and
`ContDiffAt.contDiffAt_deriv_fst` give joint `C^m` regularity of the corresponding partial
derivative of a `C^n` map, for `m + 1 ≤ n` (with global forms `ContDiff.deriv_snd` and
`ContDiff.deriv_fst`), and
`ContDiffAt.contDiffAt_iterate_deriv_fst` gives
joint `C^m` regularity of the `k`-th partial derivative in the first variable, for `m + k ≤ n`.

If a separated sum `φ ∘ Prod.fst + ψ ∘ Prod.snd` is `Cⁿ` at `(a, b)`, then each summand is `Cⁿ` at
its point (`ContDiffAt.of_comp_fst_add_comp_snd_left` and
`ContDiffAt.of_comp_fst_add_comp_snd_right`). Subtracting a jointly `C^n` family of maps `g p`
from a jointly `C^n` family `f t` gives a family that is jointly `C^n` in `(t, p)` and the point
(`ContDiffAt.sub_uncurry_prod`).

A compactly supported `C³` function on `E × ℝ` has compactly supported spatial first and second
derivative fields and a time derivative field of lower smoothness, computing its slice derivatives
at every point (`ContDiff.exists_derivative_fields_of_hasCompactSupport`).
-/

public section

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {n : WithTop ℕ∞} {s : Set E} {I : Set G} {H : E × G → F}

/-- **Slices of a map smooth near `s ×ˢ I` are smooth**: for `t ∈ I`, the slice `H (·, t)` is
smooth on `s`. -/
theorem contDiffOn_comp_prodMk_left (hH : ∀ p ∈ s ×ˢ I, ContDiffAt 𝕜 n H p) {t : G}
    (ht : t ∈ I) : ContDiffOn 𝕜 n (fun x ↦ H (x, t)) s :=
  fun x hx ↦ ((hH (x, t) ⟨hx, ht⟩).comp x (contDiff_prodMk_left t).contDiffAt).contDiffWithinAt

/-- **Composition with a graph**: a field `J z x` that is `Cⁿ` near the graph of a map `u` which is
`Cⁿ` on `s` gives a map `z ↦ J z (u z)` that is `Cⁿ` on `s`. -/
theorem contDiffOn_comp_graph {J : E → G → F} {u : E → G}
    (hJ : ∀ z ∈ s, ContDiffAt 𝕜 n (fun p : E × G ↦ J p.1 p.2) (z, u z))
    (hu : ContDiffOn 𝕜 n u s) : ContDiffOn 𝕜 n (fun z ↦ J z (u z)) s :=
  fun z hz ↦ (hJ z hz).comp₂_contDiffWithinAt contDiffWithinAt_id (hu z hz)

/-- **Slices of a family at a fixed parameter**: if `H` is `Cⁿ` on `(P × E) × G`, then for every
`p : P` the slice `(x, y) ↦ H ((p, x), y)` is `Cⁿ` on `E × G`. -/
theorem contDiff_comp_prodMap_prodMk_right {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    {H : (P × E) × G → F} (hH : ContDiff 𝕜 n H) (p : P) :
    ContDiff 𝕜 n fun q : E × G ↦ H ((p, q.1), q.2) :=
  hH.comp ((contDiff_prodMk_right p).prodMap contDiff_id)

/-- **Uncurried slices of a curried family at a fixed parameter**: if `(p, x, y) ↦ H p x y` is `Cⁿ`
on `P × E × G`, then for every `p : P` the uncurried slice `uncurry (H p)` is `Cⁿ` on `E × G`. -/
theorem contDiff_uncurry_apply {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    {H : P → E → G → F} (hH : ContDiff 𝕜 n fun q : P × E × G ↦ H q.1 q.2.1 q.2.2) (p : P) :
    ContDiff 𝕜 n (Function.uncurry (H p)) := by
  -- The uncurried slice is the joint map composed with `q ↦ (p, q)`.
  have heq : Function.uncurry (H p) = (fun q : P × E × G ↦ H q.1 q.2.1 q.2.2) ∘ (p, ·) := by
    funext q
    simp only [Function.uncurry_def, Function.comp_apply]
  rw [heq]
  exact hH.comp (contDiff_prodMk_right p)

/-- **An eventual slice of a jointly smooth family is smooth**: if `(p, x) ↦ f p x` is `Cⁿ` and
`f p = g` for `p` eventually along a nontrivial filter, then `g` is `Cⁿ`. For instance, the end
Hamiltonian of a jointly `C²` family that is constant near `±∞` is `C²`. -/
theorem contDiff_of_contDiff_uncurry_of_eventually_eq {P : Type*} [NormedAddCommGroup P]
    [NormedSpace 𝕜 P] {f : P → E → F} {g : E → F} {l : Filter P} [l.NeBot]
    (hf : ContDiff 𝕜 n (Function.uncurry f)) (hl : ∀ᶠ p in l, f p = g) : ContDiff 𝕜 n g := by
  obtain ⟨p, rfl⟩ := hl.exists
  exact hf.comp (contDiff_prodMk_right p)

/-- **An eventual slice of a jointly smooth two-parameter family is jointly smooth**: if
`((p, t), x) ↦ f (p, t) x` is `Cⁿ` and `f (p, ·) = g` for `p` eventually along a nontrivial filter,
then `(t, x) ↦ g t x` is `Cⁿ`. For instance, cylindrical data that the data of a Floer cylinder
equal for all large `s` are as smooth as those. -/
theorem contDiff_uncurry_of_contDiff_uncurry_of_eventually_eq {P T : Type*}
    [NormedAddCommGroup P] [NormedSpace 𝕜 P] [NormedAddCommGroup T] [NormedSpace 𝕜 T]
    {f : P × T → E → F} {g : T → E → F} {l : Filter P} [l.NeBot]
    (hf : ContDiff 𝕜 n (Function.uncurry f)) (hl : ∀ᶠ p in l, ∀ t, f (p, t) = g t) :
    ContDiff 𝕜 n (Function.uncurry g) := by
  obtain ⟨p, hp⟩ := hl.exists
  -- By `hp`, the uncurried `g` is the slice of `uncurry f` at the parameter `p`.
  have heq : Function.uncurry g = fun q : T × E ↦ Function.uncurry f ((p, q.1), q.2) := by
    funext q
    simp only [Function.uncurry_def, hp]
  rw [heq]
  exact contDiff_comp_prodMap_prodMk_right hf p

/-- **A family that is, along a curve, the slices of a regular family is as regular.** If `f` is
`Cⁿ` jointly in `(x, y)` on `U × G` and `g t` is the slice `f (χ t)` along a `Cⁿ` map `χ` with
values in `U`, then `g` is `Cⁿ` jointly in `(t, y)`. -/
theorem contDiff_uncurry_of_comp_eq {T : Type*} [NormedAddCommGroup T] [NormedSpace 𝕜 T]
    {f : E → G → F} {g : T → G → F} {χ : T → E} {U : Set E}
    (hf : ContDiffOn 𝕜 n (Function.uncurry f) (U ×ˢ Set.univ)) (hχ : ContDiff 𝕜 n χ)
    (hχU : ∀ t, χ t ∈ U) (hfg : ∀ t, f (χ t) = g t) : ContDiff 𝕜 n (Function.uncurry g) := by
  have h : Function.uncurry g = Function.uncurry f ∘ fun q : T × G ↦ (χ q.1, q.2) := by
    ext1 ⟨t, y⟩
    simp [hfg t]
  rw [h]
  exact hf.comp_contDiff ((hχ.comp contDiff_fst).prodMk contDiff_snd) fun q ↦ ⟨hχU q.1, trivial⟩

section ProdMap

open scoped Topology

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace 𝕜 K] {g₁ : E → F} {g₂ : G → K}
  {z : E × G}

/-- **The second derivative of a product map acts factorwise**: it sends `k` to the product map of
`D² g₁ (k.1)` and `D² g₂ (k.2)`. -/
theorem fderiv_fderiv_prodMap (hg₁ : ∀ᶠ x in 𝓝 z.1, DifferentiableAt 𝕜 g₁ x)
    (hg₂ : ∀ᶠ x in 𝓝 z.2, DifferentiableAt 𝕜 g₂ x) (h₁ : DifferentiableAt 𝕜 (fderiv 𝕜 g₁) z.1)
    (h₂ : DifferentiableAt 𝕜 (fderiv 𝕜 g₂) z.2) :
    fderiv 𝕜 (fderiv 𝕜 (Prod.map g₁ g₂)) z =
      (ContinuousLinearMap.prodMapL 𝕜 E F G K).comp
        ((fderiv 𝕜 (fderiv 𝕜 g₁) z.1).prodMap (fderiv 𝕜 (fderiv 𝕜 g₂) z.2)) := by
  have heq : fderiv 𝕜 (Prod.map g₁ g₂) =ᶠ[𝓝 z]
      ⇑(ContinuousLinearMap.prodMapL 𝕜 E F G K) ∘ Prod.map (fderiv 𝕜 g₁) (fderiv 𝕜 g₂) := by
    filter_upwards [continuousAt_fst.tendsto.eventually hg₁,
      continuousAt_snd.tendsto.eventually hg₂] with y hy₁ hy₂
    exact (HasFDerivAt.prodMap y hy₁.hasFDerivAt hy₂.hasFDerivAt).fderiv
  rw [heq.fderiv_eq]
  exact ((ContinuousLinearMap.prodMapL 𝕜 E F G K).hasFDerivAt.comp z
    (HasFDerivAt.prodMap z h₁.hasFDerivAt h₂.hasFDerivAt)).fderiv

/-- **The third derivative of a product map acts factorwise**, at a point where both factors are
`C³`. -/
theorem fderiv_fderiv_fderiv_prodMap_apply (hg₁ : ContDiffAt 𝕜 3 g₁ z.1)
    (hg₂ : ContDiffAt 𝕜 3 g₂ z.2) (k l m : E × G) :
    fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 (Prod.map g₁ g₂))) z k l m =
      (fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 g₁)) z.1 k.1 l.1 m.1,
        fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 g₂)) z.2 k.2 l.2 m.2) := by
  -- Near `z`, the second derivative is `y ↦ prodMapL ∘L (D² g₁ y.1).prodMap (D² g₂ y.2)`, written
  -- with `prodMapL ∘ Prod.map (D² g₁) (D² g₂)` inside to differentiate it.
  have heq : fderiv 𝕜 (fderiv 𝕜 (Prod.map g₁ g₂)) =ᶠ[𝓝 z] fun y ↦
      (ContinuousLinearMap.prodMapL 𝕜 E F G K).comp
        ((⇑(ContinuousLinearMap.prodMapL 𝕜 E (E →L[𝕜] F) G (G →L[𝕜] K)) ∘
          Prod.map (fderiv 𝕜 (fderiv 𝕜 g₁)) (fderiv 𝕜 (fderiv 𝕜 g₂))) y) := by
    filter_upwards [continuousAt_fst.tendsto.eventually (hg₁.eventually (by simp)).eventually_nhds,
      continuousAt_snd.tendsto.eventually (hg₂.eventually (by simp)).eventually_nhds]
      with y hy₁ hy₂
    rw [fderiv_fderiv_prodMap (hy₁.mono fun _ h ↦ h.differentiableAt (by norm_num))
      (hy₂.mono fun _ h ↦ h.differentiableAt (by norm_num))
      ((hy₁.self_of_nhds.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num))
      ((hy₂.self_of_nhds.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num))]
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd,
      ContinuousLinearMap.prodMapL_apply]
  have hd₁ := (hg₁.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  have hd₂ := (hg₂.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  have hP := HasFDerivAt.prodMap z (hd₁.differentiableAt (by norm_num)).hasFDerivAt
    (hd₂.differentiableAt (by norm_num)).hasFDerivAt
  have hA := (ContinuousLinearMap.prodMapL 𝕜 E (E →L[𝕜] F) G (G →L[𝕜] K)).hasFDerivAt.comp z hP
  have hD := (hasFDerivAt_const (ContinuousLinearMap.prodMapL 𝕜 E F G K) z).clm_comp hA
  rw [heq.fderiv_eq, hD.fderiv]
  simp only [Function.comp_apply, ContinuousLinearMap.prodMapL_apply, ContinuousLinearMap.comp_zero,
    add_zero, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_prodMap',
    ContinuousLinearMap.compL_apply, Prod.map_apply']

end ProdMap

end TauCeti

namespace ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {S : Type*} [NormedAddCommGroup S] [NormedSpace 𝕜 S]
  {T : Type*} [NormedAddCommGroup T] [NormedSpace 𝕜 T]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : WithTop ℕ∞}

/-- A slice `f t` of a family `(t, x) ↦ f t x` that is jointly `Cⁿ` is `Cⁿ`. -/
theorem uncurry_left {f : T → E → F} (hf : ContDiff 𝕜 n (Function.uncurry f)) (t : T) :
    ContDiff 𝕜 n (f t) :=
  hf.comp (contDiff_prodMk_right t)

/-- A slice `t ↦ f t x` of a family `(t, x) ↦ f t x` that is jointly `Cⁿ` is `Cⁿ`. -/
theorem uncurry_right {f : T → E → F} (hf : ContDiff 𝕜 n (Function.uncurry f)) (x : E) :
    ContDiff 𝕜 n (fun t ↦ f t x) :=
  hf.comp (contDiff_prodMk_left x)

/-- **Pulling a family back along the second projection**: if `(t, x) ↦ f t x` is `Cⁿ`, then so is
`((s, t), x) ↦ f t x`. For instance, cylindrical data `f_t` that are `Cⁿ` jointly in `t` are `Cⁿ`
as data on the cylinder `ℝ × ℝ`. -/
theorem uncurry_comp_snd {f : T → E → F} (hf : ContDiff 𝕜 n (Function.uncurry f)) :
    ContDiff 𝕜 n (Function.uncurry fun p : S × T ↦ f p.2) :=
  hf.comp (contDiff_fst.snd.prodMk contDiff_snd)

/-- **Reflecting a family in time**: if `(t, x) ↦ f t x` is `Cⁿ`, then so is
`(t, x) ↦ -f (-t) x`. For instance, the reflected Hamiltonian `H∨(t, y) = -H(-t, y)` of a jointly
`Cⁿ` time-dependent Hamiltonian is jointly `Cⁿ`. -/
theorem uncurry_neg_comp_neg {f : T → E → F} (hf : ContDiff 𝕜 n (Function.uncurry f)) :
    ContDiff 𝕜 n (Function.uncurry fun t x ↦ -f (-t) x) :=
  (hf.comp (contDiff_fst.neg.prodMk contDiff_snd)).neg

/-- **Moving the time origin of a family**: if `(t, x) ↦ f t x` is `Cⁿ`, then so is
`(t, x) ↦ f (t + a) x`. For instance, the Hamiltonian `H_a(t, y) = H(t + a, y)` whose time origin
is moved by `a` is jointly `Cⁿ` when `H` is. -/
theorem uncurry_comp_add_right {f : T → E → F} (hf : ContDiff 𝕜 n (Function.uncurry f)) (a : T) :
    ContDiff 𝕜 n (Function.uncurry fun t ↦ f (t + a)) :=
  hf.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)

/-- **The spatial differential of a jointly smooth family is jointly smooth**: if `(t, x) ↦ f t x`
is `Cⁿ`, then `(t, x) ↦ fderiv 𝕜 (f t) x` is `Cᵐ` for `m + 1 ≤ n`. This is the global form of
`ContDiffAt.fderiv_slice`. -/
theorem uncurry_fderiv {m : WithTop ℕ∞} {f : T → E → F} (hf : ContDiff 𝕜 n (Function.uncurry f))
    (hmn : m + 1 ≤ n) : ContDiff 𝕜 m (Function.uncurry fun t ↦ fderiv 𝕜 (f t)) :=
  ContDiff.fderiv (f := fun q : T × E ↦ f q.1)
    (hf.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd hmn

end ContDiff

namespace ContDiffOn

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {P E F G : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] {n : WithTop ℕ∞} {T : Set G}

/-- **Slices of a curried family over a set of parameters**: if `(p, x) ↦ f p x` is `Cⁿ` on
`O ×ˢ U`, then for every `p ∈ O` the slice `f p` is `Cⁿ` on `U`. This is the form of
`ContDiff.uncurry_left` on a set. -/
theorem uncurry_left {f : P → E → F} {O : Set P} {U : Set E}
    (hf : ContDiffOn 𝕜 n (Function.uncurry f) (O ×ˢ U)) {p : P} (hp : p ∈ O) :
    ContDiffOn 𝕜 n (f p) U :=
  hf.comp (contDiff_prodMk_right p).contDiffOn fun _ hx ↦ ⟨hp, hx⟩

/-- **Slices of a family at a fixed parameter**: if `f` is `Cⁿ` on `W ×ˢ T` for a set `W` of pairs
`(p, x)`, and `(p, x) ∈ W` for all `x ∈ U`, then the slice `(x, y) ↦ f ((p, x), y)` at `p` is `Cⁿ`
on `U ×ˢ T`. This is the form of `TauCeti.contDiff_comp_prodMap_prodMk_right` on a set. -/
theorem comp_prodMap_prodMk_right {f : (P × E) × G → F} {W : Set (P × E)} {U : Set E}
    (hf : ContDiffOn 𝕜 n f (W ×ˢ T)) {p : P} (hU : Set.MapsTo (Prod.mk p) U W) :
    ContDiffOn 𝕜 n (fun q : E × G ↦ f ((p, q.1), q.2)) (U ×ˢ T) :=
  hf.comp ((contDiff_prodMk_right p).prodMap contDiff_id).contDiffOn fun _ hq ↦ ⟨hU hq.1, hq.2⟩

/-- **Constant families are as regular as their members**: if `f` is `Cⁿ` on `U ×ˢ T`, then
`((p, x), y) ↦ f (x, y)` is `Cⁿ` on `(O ×ˢ U) ×ˢ T` for every set `O` of parameters. -/
theorem comp_prodMap_snd {f : E × G → F} {U : Set E} (hf : ContDiffOn 𝕜 n f (U ×ˢ T))
    (O : Set P) : ContDiffOn 𝕜 n (fun q : (P × E) × G ↦ f (q.1.2, q.2)) ((O ×ˢ U) ×ˢ T) :=
  hf.comp (contDiff_snd.prodMap contDiff_id).contDiffOn fun _ hq ↦ ⟨hq.1.2, hq.2⟩

/-- **Families that do not depend on a second parameter are as regular**: if `f` is `Cⁿ` on
`(O ×ˢ U) ×ˢ T`, then `(((p, b), x), y) ↦ f ((p, x), y)` is `Cⁿ` on `((O ×ˢ S) ×ˢ U) ×ˢ T` for
every set `S` of second parameters. -/
theorem comp_prodMap_prodMap_fst {Q : Type*} [NormedAddCommGroup Q] [NormedSpace 𝕜 Q]
    {f : (P × E) × G → F} {O : Set P} {U : Set E} (hf : ContDiffOn 𝕜 n f ((O ×ˢ U) ×ˢ T))
    (S : Set Q) :
    ContDiffOn 𝕜 n (fun q : ((P × Q) × E) × G ↦ f ((q.1.1.1, q.1.2), q.2))
      (((O ×ˢ S) ×ˢ U) ×ˢ T) :=
  hf.comp ((contDiff_fst.prodMap contDiff_id).prodMap contDiff_id).contDiffOn
    fun _ hq ↦ ⟨⟨hq.1.1.1, hq.1.2⟩, hq.2⟩

/-- **Members of a family over a set of parameters**: if `f` is `Cⁿ` on `(O ×ˢ univ) ×ˢ univ`, then
for every `p ∈ O` the slice `(x, y) ↦ f ((p, x), y)` is `Cⁿ` on `E × G`. This is the case of
`ContDiffOn.comp_prodMap_prodMk_right` where the slice is the whole space. -/
theorem contDiff_slice {f : (P × E) × G → F} {O : Set P}
    (hf : ContDiffOn 𝕜 n f ((O ×ˢ Set.univ) ×ˢ Set.univ)) {p : P} (hp : p ∈ O) :
    ContDiff 𝕜 n fun q : E × G ↦ f ((p, q.1), q.2) := by
  rw [← contDiffOn_univ, ← Set.univ_prod_univ]
  exact hf.comp_prodMap_prodMk_right fun _ ↦ Set.mk_mem_prod hp

/-- **Joint regularity of a family at a point**: if `f` is `Cᵐ` on `(O ×ˢ U) ×ˢ univ` for open sets
`O` and `U`, then `f` is `Cⁿ` at `((p, x), y)` for all `p ∈ O`, `x ∈ U` and `y`, and `n ≤ m`. -/
theorem contDiffAt_prod_prod_univ {m : WithTop ℕ∞} {f : (P × E) × G → F} {O : Set P} {U : Set E}
    (hf : ContDiffOn 𝕜 m f ((O ×ˢ U) ×ˢ Set.univ)) (hO : IsOpen O) (hU : IsOpen U) {p : P}
    (hp : p ∈ O) {x : E} (hx : x ∈ U) (y : G) (hn : n ≤ m) : ContDiffAt 𝕜 n f ((p, x), y) :=
  (hf.contDiffAt (((hO.prod hU).prod isOpen_univ).mem_nhds ⟨⟨hp, hx⟩, Set.mem_univ y⟩)).of_le hn

end ContDiffOn

namespace ContDiffAt

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] {p : P} {x : E}

/-- A slice `f p` of a family that is jointly `C^n` at `(p, x)` is `C^n` at `x`. -/
theorem uncurry_left {n : WithTop ℕ∞} {f : P → E → X}
    (hf : ContDiffAt 𝕜 n (Function.uncurry f) (p, x)) : ContDiffAt 𝕜 n (f p) x :=
  hf.comp x (contDiffAt_const.prodMk contDiffAt_id)

/-- The slice `q ↦ f q x` of a family that is jointly `C^n` at `(p, x)` is `C^n` at `p`. -/
theorem uncurry_right {n : WithTop ℕ∞} {f : P → E → X}
    (hf : ContDiffAt 𝕜 n (Function.uncurry f) (p, x)) : ContDiffAt 𝕜 n (fun q ↦ f q x) p :=
  hf.comp p (contDiffAt_id.prodMk contDiffAt_const)

/-- A slice `(x, y) ↦ H ((p, x), y)` of a family `H` on `(P × E) × G` that is jointly `C^n` at
`((p, x), y)` is `C^n` at `(x, y)`. -/
theorem comp_prodMap_prodMk_right {n : WithTop ℕ∞} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] {H : (P × E) × G → X} {y : G} (hH : ContDiffAt 𝕜 n H ((p, x), y)) :
    ContDiffAt 𝕜 n (fun q : E × G ↦ H ((p, q.1), q.2)) (x, y) :=
  hH.comp (x, y) ((contDiff_prodMk_right p).prodMap contDiff_id).contDiffAt

/-- Reading a function `g` on `P × E` that is `C^n` at `(p, x + d p)` at the second point moved by
a map `d` that is `C^n` at `p` gives a function `(q, y) ↦ g (q, y + d q)` that is `C^n` at
`(p, x)`. -/
theorem comp_prodMk_add {n : WithTop ℕ∞} {g : P × E → X} {d : P → E}
    (hg : ContDiffAt 𝕜 n g (p, x + d p)) (hd : ContDiffAt 𝕜 n d p) :
    ContDiffAt 𝕜 n (fun q : P × E ↦ g (q.1, q.2 + d q.1)) (p, x) :=
  hg.comp (p, x) (contDiffAt_fst.prodMk (contDiffAt_snd.add (hd.comp (p, x) contDiffAt_fst)))

/-- Composing two changes of bundle coordinates preserves their differentiability order. -/
theorem fiberComp {E' E'' F G H : Type*}
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    {n : WithTop ℕ∞} {y : E''} {v : F} {k : E'' → E'} {g : E' × F → G}
    {l : E'' × G → H} (hk : ContDiffAt 𝕜 n k y) (hg : ContDiffAt 𝕜 n g (k y, v))
    (hl : ContDiffAt 𝕜 n l (y, g (k y, v))) :
    ContDiffAt 𝕜 n (fun p : E'' × F ↦ l (p.1, g (k p.1, p.2))) (y, v) :=
  hl.comp (y, v) (contDiffAt_fst.prodMk
    (hg.comp (y, v) ((hk.comp _ contDiffAt_fst).prodMk contDiffAt_snd)))

/-- The spatial differential of a `C^n` family is `C^m` jointly in the parameter and the spatial
variable, for `m + 1 ≤ n`. -/
theorem fderiv_slice {n m : WithTop ℕ∞} {F : P × E → X}
    (hF : ContDiffAt 𝕜 n F (p, x)) (hmn : m + 1 ≤ n) :
    ContDiffAt 𝕜 m (fun q : P × E ↦ fderiv 𝕜 (fun y ↦ F (q.1, y)) q.2) (p, x) := by
  apply ContDiffAt.fderiv (n := n) (m := m) (x₀ := (p, x))
    (f := fun q : P × E ↦ fun y : E ↦ F (q.1, y)) (g := fun q : P × E ↦ q.2)
  · exact hF.comp ((p, x), x) (by fun_prop)
  · fun_prop
  · exact hmn

/-- For a `C^n` map on a product with a scalar second factor, the partial derivative in the
second variable is jointly `C^m` for `m + 1 ≤ n`. -/
theorem contDiffAt_deriv_snd {m n : WithTop ℕ∞} {g : E × 𝕜 → X} {z : E × 𝕜}
    (hg : ContDiffAt 𝕜 n g z) (hmn : m + 1 ≤ n) :
    ContDiffAt 𝕜 m (fun w : E × 𝕜 ↦ deriv (fun r ↦ g (w.1, r)) w.2) z := by
  exact ((hg.fderiv_slice hmn).clm_apply (contDiffAt_const (c := (1 : 𝕜))))
    |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ fderiv_apply_one_eq_deriv.symm)

/-- For a `C^n` map on a product with a scalar first factor, the partial derivative in the
first variable is jointly `C^m` for `m + 1 ≤ n`. -/
theorem contDiffAt_deriv_fst {m n : WithTop ℕ∞} {g : 𝕜 × E → X} {z : 𝕜 × E}
    (hg : ContDiffAt 𝕜 n g z) (hmn : m + 1 ≤ n) :
    ContDiffAt 𝕜 m (fun w : 𝕜 × E ↦ deriv (fun r ↦ g (r, w.2)) w.1) z := by
  have hswap : ContDiffAt 𝕜 n (fun w : E × 𝕜 ↦ g (w.2, w.1)) (z.2, z.1) :=
    hg.comp (z.2, z.1) (contDiffAt_snd.prodMk contDiffAt_fst)
  exact (hswap.contDiffAt_deriv_snd hmn).comp z (contDiffAt_snd.prodMk contDiffAt_fst)

/-- For a `C^n` map on a product with a scalar first factor, the `k`-th partial derivative in the
first variable is jointly `C^m` for `m + k ≤ n`. -/
theorem contDiffAt_iterate_deriv_fst {m n : WithTop ℕ∞} {g : 𝕜 × E → X} {z : 𝕜 × E}
    (hg : ContDiffAt 𝕜 n g z) {k : ℕ} (hmn : m + k ≤ n) :
    ContDiffAt 𝕜 m (fun w : 𝕜 × E ↦ deriv^[k] (fun r ↦ g (r, w.2)) w.1) z := by
  induction k generalizing n g with
  | zero => simpa using hg.of_le (by simpa using hmn)
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    refine ih (hg.contDiffAt_deriv_fst (m := m + k) ?_) le_rfl
    rw [add_assoc]
    exact_mod_cast hmn

/-- A function that is `C^n` at `(p, ψ p)` is `C^n` at `(q, ψ q)` for `q` near `p`, when `ψ` is
continuous at `p`. -/
theorem eventually_contDiffAt_graph {f : P × E → X} {ψ : P → E} {n : ℕ}
    (hf : ContDiffAt 𝕜 n f (p, ψ p)) (hψ : ContinuousAt ψ p) :
    ∀ᶠ q in nhds p, ContDiffAt 𝕜 n f (q, ψ q) :=
  (continuousAt_id.prodMk hψ).eventually (hf.eventually (by norm_num))

/-- The vertical part of the derivative of a `C¹` map is continuous along a continuous graph. -/
theorem continuousAt_fderiv_comp_inr {G : P × E → X} {ψ : P → E}
    (hG : ContDiffAt 𝕜 1 G (p, ψ p)) (hψ : ContinuousAt ψ p) :
    ContinuousAt (fun q ↦ (fderiv 𝕜 G (q, ψ q)).comp (ContinuousLinearMap.inr 𝕜 P E)) p :=
  ((hG.continuousAt_fderiv (by norm_num)).comp_of_eq
    (f := fun q ↦ (q, ψ q)) (continuousAt_id.prodMk hψ) rfl).clm_comp
    continuousAt_const

/-- The partial derivative in the second variable of a function of `(r.1, z)`, applied to a fixed
vector, is as differentiable in `r` as the function allows. -/
theorem fderiv_snd_apply {n m : WithTop ℕ∞} {f : P × E → X} {r : P × E}
    (hf : ContDiffAt 𝕜 n f r) (hmn : m + 1 ≤ n) (v : E) :
    ContDiffAt 𝕜 m (fun r : P × E ↦ fderiv 𝕜 (fun z ↦ f (r.1, z)) r.2 v) r :=
  (hf.fderiv_slice hmn).clm_apply contDiffAt_const

/-- If a separated sum `φ ∘ Prod.fst + ψ ∘ Prod.snd` is `Cⁿ` at `(a, b)`, then `φ` is `Cⁿ` at `a`:
restrict to the slice `y = b` and subtract the constant `ψ b`. -/
theorem of_comp_fst_add_comp_snd_left {n : WithTop ℕ∞} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {φ : E → X} {ψ : F → X} {a : E} {b : F}
    (h : ContDiffAt 𝕜 n (φ ∘ Prod.fst + ψ ∘ Prod.snd) (a, b)) : ContDiffAt 𝕜 n φ a := by
  have hφ : ContDiffAt 𝕜 n (fun x ↦ φ x + ψ b) a := by
    simpa [Function.comp_def] using h.comp (f := fun x : E ↦ (x, b)) a (by fun_prop)
  simpa using hφ.sub (contDiffAt_const (c := ψ b))

/-- If a separated sum `φ ∘ Prod.fst + ψ ∘ Prod.snd` is `Cⁿ` at `(a, b)`, then `ψ` is `Cⁿ` at `b`:
restrict to the slice `x = a` and subtract the constant `φ a`. -/
theorem of_comp_fst_add_comp_snd_right {n : WithTop ℕ∞} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {φ : E → X} {ψ : F → X} {a : E} {b : F}
    (h : ContDiffAt 𝕜 n (φ ∘ Prod.fst + ψ ∘ Prod.snd) (a, b)) : ContDiffAt 𝕜 n ψ b := by
  have hψ : ContDiffAt 𝕜 n (fun y ↦ φ a + ψ y) b := by
    simpa [Function.comp_def] using h.comp (f := fun y : F ↦ (a, y)) b (by fun_prop)
  simpa using hψ.sub (contDiffAt_const (c := φ a))

/-- Subtracting the members `g p` of a family of maps that is `C^n` jointly in the parameter `p`
and the point from a family `f t` that is jointly `C^n` gives a family that is jointly `C^n` in
both parameters and the point. -/
theorem sub_uncurry_prod {n : WithTop ℕ∞} {T : Type*} [NormedAddCommGroup T] [NormedSpace 𝕜 T]
    {f : T → E → X} {g : P → E → X} {t : T}
    (hf : ContDiffAt 𝕜 n (Function.uncurry f) (t, x))
    (hg : ContDiffAt 𝕜 n (fun q : P × E ↦ g q.1 q.2) (p, x)) :
    ContDiffAt 𝕜 n (fun q : (T × P) × E ↦ f q.1.1 q.2 - g q.1.2 q.2) ((t, p), x) :=
  (hf.comp ((t, p), x) (contDiffAt_fst.fst.prodMk contDiffAt_snd)).sub
    (hg.comp ((t, p), x) (contDiffAt_fst.snd.prodMk contDiffAt_snd))

end ContDiffAt

namespace ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {T : Type*} [NormedAddCommGroup T] [NormedSpace 𝕜 T]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : WithTop ℕ∞}

/-- The spatial differential of a `C^n` family is `C^m` jointly in the parameter and the spatial
variable, for `m + 1 ≤ n`. -/
theorem fderiv_slice {m : WithTop ℕ∞} {f : T × E → F} (hf : ContDiff 𝕜 n f) (hmn : m + 1 ≤ n) :
    ContDiff 𝕜 m (fun q : T × E ↦ fderiv 𝕜 (fun y ↦ f (q.1, y)) q.2) :=
  contDiff_iff_contDiffAt.2 fun _ ↦ hf.contDiffAt.fderiv_slice hmn

/-- For a `C^n` map on a product with a scalar second factor, the partial derivative in the
second variable is jointly `C^m` for `m + 1 ≤ n`. -/
theorem deriv_snd {m : WithTop ℕ∞} {g : E × 𝕜 → F} (hg : ContDiff 𝕜 n g) (hmn : m + 1 ≤ n) :
    ContDiff 𝕜 m (fun w : E × 𝕜 ↦ deriv (fun r ↦ g (w.1, r)) w.2) :=
  contDiff_iff_contDiffAt.2 fun _ ↦ hg.contDiffAt.contDiffAt_deriv_snd hmn

/-- For a `C^n` map on a product with a scalar first factor, the partial derivative in the
first variable is jointly `C^m` for `m + 1 ≤ n`. -/
theorem deriv_fst {m : WithTop ℕ∞} {g : 𝕜 × E → F} (hg : ContDiff 𝕜 n g) (hmn : m + 1 ≤ n) :
    ContDiff 𝕜 m (fun w : 𝕜 × E ↦ deriv (fun r ↦ g (r, w.2)) w.1) :=
  contDiff_iff_contDiffAt.2 fun _ ↦ hg.contDiffAt.contDiffAt_deriv_fst hmn

end ContDiff

namespace ContDiffAt

open scoped NNReal

variable {𝕂 : Type*} [RCLike 𝕂]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕂 P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕂 X] {p : P}

/-- **A `C¹` family is Lipschitz between two graphs meeting at a point.** If `f` is `C¹` at
`(p, ψ p)` and two maps `ψ` and `φ`, continuous at `p`, agree at `p`, then near `p` the values of
`f` along the two graphs differ by at most a fixed multiple of `‖ψ q - φ q‖`. -/
theorem exists_eventually_norm_sub_le {f : P × E → X} {ψ φ : P → E}
    (hf : ContDiffAt 𝕂 1 f (p, ψ p)) (hψ : ContinuousAt ψ p) (hφ : ContinuousAt φ p)
    (h : ψ p = φ p) :
    ∃ K : ℝ≥0, ∀ᶠ q in nhds p, ‖f (q, ψ q) - f (q, φ q)‖ ≤ K * ‖ψ q - φ q‖ := by
  obtain ⟨K, t, ht, hK⟩ := hf.exists_lipschitzOnWith
  have hψ' : ∀ᶠ q in nhds p, (q, ψ q) ∈ t := (continuousAt_id.prodMk hψ).preimage_mem_nhds ht
  have hφ' : ∀ᶠ q in nhds p, (q, φ q) ∈ t :=
    (continuousAt_id.prodMk hφ).preimage_mem_nhds (by simpa [h] using ht)
  refine ⟨K, ?_⟩
  filter_upwards [hψ', hφ'] with q h₁ h₂
  simpa [dist_eq_norm, Prod.dist_eq] using hK.dist_le_mul _ h₁ _ h₂

end ContDiffAt

noncomputable section DerivativeFields

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

-- These shortcuts keep nested operator-space instance search shallow.
private local instance : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance

/-- The spatial first and second derivative fields and the time derivative field of a compactly
supported `C³` function on a product with a real second factor are compactly supported, of the
expected smoothness, and compute its slice derivatives at every point. -/
theorem ContDiff.exists_derivative_fields_of_hasCompactSupport {f : E × ℝ → F}
    (hf : ContDiff ℝ 3 f) (hs : HasCompactSupport f) :
    ∃ (fx : E × ℝ → E →L[ℝ] F) (fxx : E × ℝ → E →L[ℝ] E →L[ℝ] F) (ft : E × ℝ → F),
      ContDiff ℝ 2 fx ∧ HasCompactSupport fx ∧ ContDiff ℝ 1 fxx ∧ HasCompactSupport fxx ∧
      ContDiff ℝ 2 ft ∧ HasCompactSupport ft ∧
      (∀ p : E × ℝ, HasFDerivAt (fun y ↦ f (y, p.2)) (fx p) p.1) ∧
      (∀ p : E × ℝ, HasFDerivAt (fun y ↦ fx (y, p.2)) (fxx p) p.1) ∧
      (∀ p : E × ℝ, HasDerivAt (fun s : ℝ ↦ f (p.1, s)) (ft p) p.2) := by
  -- Restrict the ordinary derivatives to spatial directions and to the unit time direction.
  let ι : E →L[ℝ] E × ℝ := ContinuousLinearMap.inl ℝ E ℝ
  let R : (E × ℝ →L[ℝ] F) →L[ℝ] E →L[ℝ] F := ι.precomp F
  let S : (E × ℝ →L[ℝ] E →L[ℝ] F) →L[ℝ] E →L[ℝ] E →L[ℝ] F :=
    ι.precomp (E →L[ℝ] F)
  let fx : E × ℝ → E →L[ℝ] F := R ∘ fderiv ℝ f
  have hfx : ContDiff ℝ 2 fx :=
    (R.contDiff (n := 2)).comp (hf.fderiv_right (by norm_num))
  have hsfx : HasCompactSupport fx := (hs.fderiv ℝ).comp_left (map_zero R)
  let fxx : E × ℝ → E →L[ℝ] E →L[ℝ] F := S ∘ fderiv ℝ fx
  have hfxx : ContDiff ℝ 1 fxx :=
    (S.contDiff (n := 1)).comp (hfx.fderiv_right (by norm_num))
  have hsfxx : HasCompactSupport fxx :=
    (hsfx.fderiv ℝ).comp_left (map_zero S)
  let ft : E × ℝ → F := (ContinuousLinearMap.apply ℝ F ((0, 1) : E × ℝ)) ∘ fderiv ℝ f
  have hft : ContDiff ℝ 2 ft :=
    ((ContinuousLinearMap.apply ℝ F ((0, 1) : E × ℝ)).contDiff (n := 2)).comp
      (hf.fderiv_right (by norm_num))
  have hsft : HasCompactSupport ft :=
    (hs.fderiv ℝ).comp_left (map_zero (ContinuousLinearMap.apply ℝ F ((0, 1) : E × ℝ)))
  refine ⟨fx, fxx, ft, hfx, hsfx, hfxx, hsfxx, hft, hsft, fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_⟩
  · simpa [fx, R, ι, Function.comp_def] using
      (hf.differentiable (by norm_num) p).hasFDerivAt_slice_fst
  · simpa [fxx, S, ι, Function.comp_def] using
      (hfx.differentiable (by norm_num) p).hasFDerivAt_slice_fst
  · simpa [ft, Function.comp_def] using
      ((hf.differentiable (by simp) _).hasFDerivAt.comp p.2
        ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))).hasDerivAt

end DerivativeFields
