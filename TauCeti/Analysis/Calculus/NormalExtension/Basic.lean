/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import TauCeti.Analysis.Calculus.ContDiff.TendstoAt
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-!
# Normal extensions for adapted coordinates

The map `normalExtension γ A (x, y) = γ x + A x y` extends a parametrization by prescribed
normal directions. Its derivative on the zero section requires only continuity of the normal
frame, rather than differentiability of that frame.

The adapted extension uses `A x = J (γ x) ∘ Dγ x`. If `γ` is `C^(n+1)` and `J` is `C^n`, this
extension is `C^n`, including finite orders. The ambient almost complex field is given by its
continuous-linear endomorphisms in coordinates. These extensions are candidate charts for
coordinates adapted to a totally real submanifold.

## Main declarations

* `normalExtension`: a parametrization extended by a prescribed normal frame.
* `contDiffOn_normalExtension`: regularity on coordinate domains.
* `hasFDerivAt_normalExtension_zero`: its first jet for merely continuous normal frames.
* `hasFDerivAt_normalExtension`: its first jet off the zero section, for differentiable frames.
* `norm_fderiv_normalExtension_sub_le`: that jet differs from the zero-section one by `O(‖y‖)`.
* `adaptedNormalExtension`: the frame obtained by applying `J` to the tangential derivative.
* `contDiffOn_adaptedNormalExtension`: finite regularity on open coordinate domains.
* `fderiv_adaptedNormalExtension_intertwines`: complex linearity of the adapted first jet.
* `tendstoContDiffAt_adaptedNormalExtension`: `C^ℓ` convergence of the adapted extensions for
  structures converging in `C^ℓ`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Exercise B.4.10.
-/

public noncomputable section

open scoped Topology ContDiff

namespace TauCeti

variable {𝕜 V W E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Extend a parametrization by a prescribed family of normal directions. -/
def normalExtension (γ : V → W) (A : V → E →L[𝕜] W) (p : V × E) : W :=
  γ p.1 + A p.1 p.2

omit [NormedAddCommGroup V] [NormedSpace 𝕜 V] in
/-- Evaluate a normal extension at an arbitrary point. -/
@[simp]
theorem normalExtension_apply (γ : V → W) (A : V → E →L[𝕜] W) (p : V × E) :
    normalExtension γ A p = γ p.1 + A p.1 p.2 := by rfl

omit [NormedAddCommGroup V] [NormedSpace 𝕜 V] in
/-- The extension agrees with its parametrization on the zero section. -/
theorem normalExtension_zero (γ : V → W) (A : V → E →L[𝕜] W) (x : V) :
    normalExtension γ A (x, 0) = γ x := by simp [normalExtension]

/-- The normal extension has the common regularity of its parametrization and its frame. -/
theorem contDiff_normalExtension {γ : V → W} {A : V → E →L[𝕜] W} {n : ℕ∞ω}
    (hγ : ContDiff 𝕜 n γ) (hA : ContDiff 𝕜 n A) :
    ContDiff 𝕜 n (normalExtension γ A) :=
  (hγ.comp contDiff_fst).add ((hA.comp contDiff_fst).clm_apply contDiff_snd)

/-- Regularity of the extension is local in its tangential variable. -/
theorem contDiffAt_normalExtension {γ : V → W} {A : V → E →L[𝕜] W} {n : ℕ∞ω}
    {x : V} {y : E} (hγ : ContDiffAt 𝕜 n γ x) (hA : ContDiffAt 𝕜 n A x) :
    ContDiffAt 𝕜 n (normalExtension γ A) (x, y) :=
  (hγ.comp (x, y) contDiffAt_fst).add
    ((hA.comp (x, y) contDiffAt_fst).clm_apply contDiffAt_snd)

/-- The extension is `C^n` on `U ×ˢ univ` where its parametrization and its frame are `C^n` on
`U`. -/
theorem contDiffOn_normalExtension {γ : V → W} {A : V → E →L[𝕜] W} {n : ℕ∞ω} {U : Set V}
    (hγ : ContDiffOn 𝕜 n γ U) (hA : ContDiffOn 𝕜 n A U) :
    ContDiffOn 𝕜 n (normalExtension γ A) (U ×ˢ Set.univ) := by
  have hfst : Set.MapsTo (Prod.fst : V × E → V) (U ×ˢ Set.univ) U := fun _ hp ↦ hp.1
  exact (hγ.comp contDiffOn_fst hfst).add ((hA.comp contDiffOn_fst hfst).clm_apply contDiffOn_snd)

/-- On the zero section, continuity of the normal frame suffices for the first-jet formula.
No derivative of that frame is required. -/
theorem hasFDerivAt_normalExtension_zero {γ : V → W} {A : V → E →L[𝕜] W} {x : V}
    {D : V →L[𝕜] W} (hγ : HasFDerivAt γ D x) (hA : ContinuousAt A x) :
    HasFDerivAt (normalExtension γ A) (D.coprod (A x)) (x, 0) := by
  have hAc : ContinuousWithinAt (fun p : V × E ↦ A p.1) Set.univ (x, 0) :=
    (hA.comp continuousAt_fst).continuousWithinAt
  have hnormal := (HasFDerivWithinAt.clm_apply_of_eq_zero hAc
    (hasFDerivAt_snd.hasFDerivWithinAt) rfl).hasFDerivAt_of_univ
  exact ((hγ.comp (x, 0) hasFDerivAt_fst).add hnormal).congr_fderiv
    (ContinuousLinearMap.ext fun p ↦ by simp [ContinuousLinearMap.coprod_apply])

/-- Off the zero section the derivative of a normal extension also differentiates the frame:
at `(x, y)` it is `(v, w) ↦ Dγ v + A x w + (DA v) y`. -/
theorem hasFDerivAt_normalExtension {γ : V → W} {A : V → E →L[𝕜] W} {x : V} {y : E}
    {D : V →L[𝕜] W} {DA : V →L[𝕜] E →L[𝕜] W} (hγ : HasFDerivAt γ D x) (hA : HasFDerivAt A DA x) :
    HasFDerivAt (normalExtension γ A)
      (D.coprod (A x) + (DA.flip y).comp (ContinuousLinearMap.fst 𝕜 V E)) (x, y) :=
  ((hγ.comp (x, y) hasFDerivAt_fst).add
    ((hA.comp (x, y) hasFDerivAt_fst).clm_apply hasFDerivAt_snd)).congr_fderiv
      (ContinuousLinearMap.ext fun p ↦ by simp [ContinuousLinearMap.coprod_apply, add_assoc])

/-- The derivatives of a normal extension at `(x, y)` and at `(x, 0)` differ by `(DA ·) y`, so
by at most `‖DA‖ ‖y‖`. -/
theorem norm_fderiv_normalExtension_sub_le {γ : V → W} {A : V → E →L[𝕜] W} {x : V} {y : E}
    (hγ : DifferentiableAt 𝕜 γ x) (hA : DifferentiableAt 𝕜 A x) :
    ‖fderiv 𝕜 (normalExtension γ A) (x, y) - fderiv 𝕜 (normalExtension γ A) (x, 0)‖ ≤
      ‖fderiv 𝕜 A x‖ * ‖y‖ := by
  rw [(hasFDerivAt_normalExtension hγ.hasFDerivAt hA.hasFDerivAt (y := y)).fderiv,
    (hasFDerivAt_normalExtension hγ.hasFDerivAt hA.hasFDerivAt (y := 0)).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p ↦ ?_
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, map_zero, zero_apply, add_zero, add_sub_cancel_left,
    ContinuousLinearMap.coe_fst']
  calc ‖fderiv 𝕜 A x p.1 y‖ ≤ ‖fderiv 𝕜 A x‖ * ‖p.1‖ * ‖y‖ :=
        ContinuousLinearMap.le_opNorm₂ _ _ _
    _ ≤ ‖fderiv 𝕜 A x‖ * ‖y‖ * ‖p‖ := by
        rw [mul_right_comm]
        gcongr
        exact norm_fst_le p

/-- The derivative of a normal extension along the zero section is its doubled frame. -/
theorem fderiv_normalExtension_zero {γ : V → W} {A : V → E →L[𝕜] W} {x : V}
    (hγ : DifferentiableAt 𝕜 γ x) (hA : ContinuousAt A x) :
    fderiv 𝕜 (normalExtension γ A) (x, 0) = (fderiv 𝕜 γ x).coprod (A x) :=
  (hasFDerivAt_normalExtension_zero hγ.hasFDerivAt hA).fderiv

/-- The normal extension used to build coordinates adapted to a totally real submanifold. -/
def adaptedNormalExtension (γ : V → W) (J : W → W →L[𝕜] W) : V × V → W :=
  normalExtension γ (fun x ↦ (J (γ x)).comp (fderiv 𝕜 γ x))

/-- Express the adapted extension through its prescribed normal frame. -/
theorem adaptedNormalExtension_eq_normalExtension (γ : V → W) (J : W → W →L[𝕜] W) :
    adaptedNormalExtension γ J =
      normalExtension γ (fun x ↦ (J (γ x)).comp (fderiv 𝕜 γ x)) := by rfl

/-- Evaluate an adapted normal extension at an arbitrary point. -/
@[simp]
theorem adaptedNormalExtension_apply (γ : V → W) (J : W → W →L[𝕜] W) (p : V × V) :
    adaptedNormalExtension γ J p = γ p.1 + J (γ p.1) (fderiv 𝕜 γ p.1 p.2) := by rfl

/-- The adapted extension agrees with the parametrized submanifold. -/
theorem adaptedNormalExtension_zero (γ : V → W) (J : W → W →L[𝕜] W) (x : V) :
    adaptedNormalExtension γ J (x, 0) = γ x := by
  simp [adaptedNormalExtension]

/-- The adapted extension is `C^n` for a `C^(n+1)` parametrization and `C^n` structure.
In particular a smooth parametrization costs no derivative of the almost complex field. -/
theorem contDiff_adaptedNormalExtension {γ : V → W} {J : W → W →L[𝕜] W} {n : ℕ∞ω}
    (hγ : ContDiff 𝕜 (n + 1) γ) (hJ : ContDiff 𝕜 n J) :
    ContDiff 𝕜 n (adaptedNormalExtension γ J) := by
  have hγn := hγ.of_le (le_self_add : n ≤ n + 1)
  exact contDiff_normalExtension hγn ((hJ.comp hγn).clm_comp (hγ.fderiv_right le_rfl))

/-- The local regularity statement, suitable for coordinate domains. -/
theorem contDiffAt_adaptedNormalExtension {γ : V → W} {J : W → W →L[𝕜] W} {n : ℕ∞ω}
    {x y : V} (hγ : ContDiffAt 𝕜 (n + 1) γ x) (hJ : ContDiffAt 𝕜 n J (γ x)) :
    ContDiffAt 𝕜 n (adaptedNormalExtension γ J) (x, y) := by
  have hγn := hγ.of_le (le_self_add : n ≤ n + 1)
  exact contDiffAt_normalExtension hγn
    ((hJ.comp x hγn).clm_comp (hγ.fderiv_right le_rfl))

/-- If `γ` is `C^(n+1)` on an open `U` and maps it into any set `Ω` on which `J` is `C^n`,
the adapted extension is `C^n` on `U ×ˢ univ`. No openness of `Ω` is required. -/
theorem contDiffOn_adaptedNormalExtension {γ : V → W} {J : W → W →L[𝕜] W} {n : ℕ∞ω}
    {U : Set V} {Ω : Set W} (hU : IsOpen U)
    (hγ : ContDiffOn 𝕜 (n + 1) γ U) (hJ : ContDiffOn 𝕜 n J Ω)
    (hγΩ : Set.MapsTo γ U Ω) :
    ContDiffOn 𝕜 n (adaptedNormalExtension γ J) (U ×ˢ Set.univ) := by
  have hγn := hγ.of_le (le_self_add : n ≤ n + 1)
  exact contDiffOn_normalExtension hγn
    ((hJ.comp hγn hγΩ).clm_comp (hγ.fderiv_of_isOpen hU le_rfl))

/-- The adapted first jet requires only a `C^1` parametrization and a continuous structure
at the base point. In particular it does not consume a derivative of `J`. -/
theorem hasFDerivAt_adaptedNormalExtension_zero {γ : V → W} {J : W → W →L[𝕜] W} {x : V}
    (hγ : ContDiffAt 𝕜 1 γ x) (hJ : ContinuousAt J (γ x)) :
    HasFDerivAt (adaptedNormalExtension γ J)
      ((fderiv 𝕜 γ x).coprod ((J (γ x)).comp (fderiv 𝕜 γ x))) (x, 0) :=
  hasFDerivAt_normalExtension_zero (hγ.differentiableAt one_ne_zero).hasFDerivAt
    ((hJ.comp hγ.continuousAt).clm_comp (hγ.continuousAt_fderiv one_ne_zero))

/-- Along the zero section, the tangential derivatives are `Dγ` and the normal derivatives
are `J ∘ Dγ`. -/
theorem fderiv_adaptedNormalExtension_zero {γ : V → W} {J : W → W →L[𝕜] W} {x : V}
    (hγ : ContDiffAt 𝕜 1 γ x) (hJ : ContinuousAt J (γ x)) :
    fderiv 𝕜 (adaptedNormalExtension γ J) (x, 0) =
      (fderiv 𝕜 γ x).coprod ((J (γ x)).comp (fderiv 𝕜 γ x)) :=
  (hasFDerivAt_adaptedNormalExtension_zero hγ hJ).fderiv

/-- The adapted derivative intertwines the standard product structure with the ambient
almost complex structure. Only its square identity at the base point is needed. -/
theorem fderiv_adaptedNormalExtension_intertwines {γ : V → W} {J : W → W →L[𝕜] W} {x : V}
    (hγ : ContDiffAt 𝕜 1 γ x) (hJ : ContinuousAt J (γ x))
    (hsq : ∀ v, J (γ x) (J (γ x) v) = -v) (v w : V) :
    fderiv 𝕜 (adaptedNormalExtension γ J) (x, 0) (-w, v) =
      J (γ x) (fderiv 𝕜 (adaptedNormalExtension γ J) (x, 0) (v, w)) := by
  rw [fderiv_adaptedNormalExtension_zero hγ hJ]
  simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply, map_neg,
    map_add, hsq]
  abel

/-- For a linear parametrization, the extension evaluates without a derivative operator. -/
theorem _root_.ContinuousLinearMap.adaptedNormalExtension_apply (L : V →L[𝕜] W)
    (J : W → W →L[𝕜] W) (p : V × V) :
    adaptedNormalExtension L J p = L p.1 + J (L p.1) (L p.2) := by
  simp [adaptedNormalExtension, normalExtension, ContinuousLinearMap.fderiv]

/-- The standard real locus in a product has the identity as its adapted extension. -/
@[simp]
theorem adaptedNormalExtension_inl :
    adaptedNormalExtension (ContinuousLinearMap.inl 𝕜 V V)
      (fun _ ↦ (-ContinuousLinearMap.snd 𝕜 V V).prod (ContinuousLinearMap.fst 𝕜 V V)) = id := by
  funext p
  rw [ContinuousLinearMap.adaptedNormalExtension_apply]
  ext <;> simp

/-- The extension depends on the structure only along the parametrized submanifold. -/
theorem adaptedNormalExtension_congr {γ : V → W} {J K : W → W →L[𝕜] W}
    (h : ∀ x, J (γ x) = K (γ x)) :
    adaptedNormalExtension γ J = adaptedNormalExtension γ K := by
  funext p
  simp only [adaptedNormalExtension, normalExtension, h]

omit [NormedAddCommGroup V] [NormedSpace 𝕜 V] in
/-- Changing the normal frame changes the extension by its action on the normal coordinate. -/
theorem normalExtension_sub_normalExtension (γ : V → W) (A B : V → E →L[𝕜] W) (p : V × E) :
    normalExtension γ A p - normalExtension γ B p = (A p.1 - B p.1) p.2 := by
  simp [normalExtension]

/-- Perturbations of the ambient structure are amplified only by the tangential derivative
and the size of the normal coordinate. -/
theorem norm_adaptedNormalExtension_sub_le (γ : V → W) (J K : W → W →L[𝕜] W)
    (p : V × V) :
    ‖adaptedNormalExtension γ J p - adaptedNormalExtension γ K p‖ ≤
      ‖J (γ p.1) - K (γ p.1)‖ * ‖fderiv 𝕜 γ p.1‖ * ‖p.2‖ := by
  rw [adaptedNormalExtension_eq_normalExtension, adaptedNormalExtension_eq_normalExtension,
    normalExtension_sub_normalExtension, ← ContinuousLinearMap.sub_comp]
  exact ContinuousLinearMap.le_of_opNorm_le _ (ContinuousLinearMap.opNorm_comp_le _ _) _

/-- The first jet is Lipschitz in the value of the ambient structure along the submanifold.
This is a quantitative comparison of actual derivatives, with no derivative assumption on `J`. -/
theorem norm_fderiv_adaptedNormalExtension_sub_le {γ : V → W}
    {J K : W → W →L[𝕜] W} {x : V} (hγ : ContDiffAt 𝕜 1 γ x)
    (hJ : ContinuousAt J (γ x)) (hK : ContinuousAt K (γ x)) :
    ‖fderiv 𝕜 (adaptedNormalExtension γ J) (x, 0) -
        fderiv 𝕜 (adaptedNormalExtension γ K) (x, 0)‖ ≤
      ‖J (γ x) - K (γ x)‖ * ‖fderiv 𝕜 γ x‖ := by
  rw [fderiv_adaptedNormalExtension_zero hγ hJ,
    fderiv_adaptedNormalExtension_zero hγ hK]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro p
  simp only [sub_apply, ContinuousLinearMap.coprod_apply, add_sub_add_left_eq_sub]
  rw [← sub_apply, ← ContinuousLinearMap.sub_comp]
  exact (ContinuousLinearMap.le_of_opNorm_le _
    (ContinuousLinearMap.opNorm_comp_le _ _) _).trans
      (mul_le_mul_of_nonneg_left (norm_snd_le p)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

section Convergence

open Set Filter

/-- Normal extensions with a fixed parametrization inherit joint convergence of their frames,
through every derivative order shared by the data. -/
theorem tendstoContDiffAt_normalExtension {ι : Type*} {l : Filter ι} {n : ℕ∞}
    {γ : V → W} {A : ι → V → E →L[𝕜] W} {A₀ : V → E →L[𝕜] W}
    {U : Set V} {p : V × E} (hU : IsOpen U) (hp : p.1 ∈ U) (hγ : ContDiffOn 𝕜 n γ U)
    (hA : ∀ᶠ i in l, ContDiffOn 𝕜 n (A i) U) (hA₀ : ContDiffOn 𝕜 n A₀ U)
    (h : TendstoContDiffAt 𝕜 n A A₀ l p.1) :
    TendstoContDiffAt 𝕜 n (fun i ↦ normalExtension γ (A i)) (normalExtension γ A₀) l p := by
  let D := U ×ˢ (univ : Set E)
  have hD : IsOpen D := hU.prod isOpen_univ
  have hpD : p ∈ D := ⟨hp, mem_univ _⟩
  have hfst : MapsTo Prod.fst D U := fun _ hq ↦ hq.1
  have hbase : ContDiffOn 𝕜 n (fun q : V × E ↦ (γ q.1, q.2)) D :=
    (hγ.comp contDiffOn_fst hfst).prodMk contDiffOn_snd
  let assemble : (E →L[𝕜] W) × (W × E) → W := fun q ↦ q.2.1 + q.1 q.2.2
  have hassemble : ContDiff 𝕜 n assemble := by
    unfold assemble
    fun_prop
  have hform (B : V → E →L[𝕜] W) :
      normalExtension γ B = fun q ↦ assemble (B q.1, (γ q.1, q.2)) := by
    funext q
    rw [normalExtension_apply]
  have hA' := h.comp_const_of_contDiffOn hD hU hpD contDiffOn_fst hfst hA hA₀
  simp only [hform]
  exact hA'.comp_prod_const_of_contDiffOn hD hpD
    (hA.mono fun _ hi ↦ hi.comp contDiffOn_fst hfst) (hA₀.comp contDiffOn_fst hfst)
    hbase hassemble

end Convergence

section Family

open Set Filter

variable {ι : Type*} {l : Filter ι} {J : ι → W → W →L[𝕜] W} {J₀ : W → W →L[𝕜] W} {γ : V → W}
  {U : Set V} {Ω : Set W} {ℓ : ℕ∞}

/-- **The adapted extensions converge in `C^ℓ`.** Let `ℓ : ℕ∞`, and let `γ` be `C^(ℓ+1)` on an
open `U`, mapping it into an open `Ω` on which `J₀` and eventually all `J i` are `C^ℓ`. If
`J i → J₀` in `C^ℓ` at `γ x` for some `x ∈ U`, then the adapted extensions
`adaptedNormalExtension γ (J i)` converge in `C^ℓ` to `adaptedNormalExtension γ J₀` at every point
`(x, y)`. -/
theorem tendstoContDiffAt_adaptedNormalExtension (hU : IsOpen U) (hΩ : IsOpen Ω)
    (hγ : ContDiffOn 𝕜 ((ℓ : ℕ∞ω) + 1) γ U) (hγΩ : MapsTo γ U Ω)
    (hJ : ∀ᶠ i in l, ContDiffOn 𝕜 ℓ (J i) Ω) (hJ₀ : ContDiffOn 𝕜 ℓ J₀ Ω) {p : V × V}
    (hp : p.1 ∈ U) (hconv : TendstoContDiffAt 𝕜 ℓ J J₀ l (γ p.1)) :
    TendstoContDiffAt 𝕜 ℓ (fun i ↦ adaptedNormalExtension γ (J i))
      (adaptedNormalExtension γ J₀) l p := by
  have hγℓ : ContDiffOn 𝕜 ℓ γ U := hγ.of_le le_self_add
  have hD : ContDiffOn 𝕜 ℓ (fderiv 𝕜 γ) U := hγ.fderiv_of_isOpen hU le_rfl
  let assemble : (W →L[𝕜] W) × (V →L[𝕜] W) → V →L[𝕜] W := fun q ↦ q.1.comp q.2
  have hassemble : ContDiff 𝕜 ℓ assemble := contDiff_fst.clm_comp contDiff_snd
  have hframe (K : W → W →L[𝕜] W) (hK : ContDiffOn 𝕜 ℓ K Ω) :
      ContDiffOn 𝕜 ℓ (fun x ↦ (K (γ x)).comp (fderiv 𝕜 γ x)) U :=
    (hK.comp hγℓ hγΩ).clm_comp hD
  have hJ' := hconv.comp_const_of_contDiffOn hU hΩ hp hγℓ hγΩ hJ hJ₀
  have hframe' : TendstoContDiffAt 𝕜 ℓ
      (fun i x ↦ (J i (γ x)).comp (fderiv 𝕜 γ x))
      (fun x ↦ (J₀ (γ x)).comp (fderiv 𝕜 γ x)) l p.1 :=
    hJ'.comp_prod_const_of_contDiffOn hU hp (hJ.mono fun _ hi ↦ hi.comp hγℓ hγΩ)
      (hJ₀.comp hγℓ hγΩ) hD hassemble
  simp only [adaptedNormalExtension_eq_normalExtension]
  exact tendstoContDiffAt_normalExtension hU hp hγℓ (hJ.mono fun _ hi ↦ hframe _ hi)
    (hframe J₀ hJ₀) hframe'

end Family

end TauCeti
