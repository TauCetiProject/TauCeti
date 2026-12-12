/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Polarization.Observable
public import TauCeti.Geometry.Symplectic.Prequantization.Operator
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# Polarized sections

Let `∇` be a connection on a vector bundle over `M` and `P` a distribution on `M`. A section `s`
is **polarized** along `P`, or covariantly constant along `P`, when `∇_Z s = 0` on `U` for every
vector field `Z` which is smooth and tangent to `P` on an open set `U`
(`CovariantDerivative.IsPolarizedSection`). In geometric quantization `P` is a polarization of a
symplectic manifold and `∇` the connection of a prequantum line; the polarized sections are the
candidate quantum states, and the observables that act on them are the functions whose Hamiltonian
vector fields preserve `P`.

* The condition is tested on local vector fields, but for a smooth distribution it is equivalent to
  the pointwise condition `∇_v s = 0` for every `v ∈ P x`, since each such `v` extends to a local
  smooth field tangent to `P` (`CovariantDerivative.isPolarizedSection_iff_forall_mem`). For a
  constant submodule of a normed model space this holds in any dimension
  (`CovariantDerivative.IsPolarizedSection.apply_eq_zero_of_mem_const`).
* Polarized differentiable sections are closed under addition, negation, subtraction, constant
  scalar multiplication and multiplication by the basic functions of `P`
  (`CovariantDerivative.IsPolarizedSection.add`, `CovariantDerivative.IsPolarizedSection.neg`,
  `CovariantDerivative.IsPolarizedSection.sub`, `CovariantDerivative.IsPolarizedSection.const_smul`,
  `CovariantDerivative.IsPolarizedSection.smul_of_mem_basicFunctions`), so they form a submodule
  `CovariantDerivative.polarizedSections`. On the trivial complex line they are closed under
  complex scalars when the connection commutes with them
  (`CovariantDerivative.IsPolarizedSection.complex_const_smul`), and form the complex vector space
  `CovariantDerivative.complexPolarizedSections`.
* **Observables preserve polarized sections.** Let `σ` be nondegenerate, `ℏ ≠ 0`, and let `∇` be
  a connection on the trivial complex line commuting with complex scalars and with curvature
  `R(X, Y) = -(i/ℏ) σ(X, Y)`. If the Hamiltonian vector field of a smooth function `f` preserves
  `P`, then the prequantum operator `Q_f = iℏ ∇_{X_f} + f` sends `C²` polarized sections to
  polarized sections (`TauCeti.SmoothTwoForm.isPolarizedSection_prequantumOperator`). For a local
  field `Z` tangent to `P`,
  `∇_Z (Q_f s) = iℏ (R(Z, X_f) s + ∇_{X_f} ∇_Z s + ∇_{[Z, X_f]} s) + f ∇_Z s + Z(f) s`,
  where `∇_Z s` vanishes near the point, `[Z, X_f] = -[X_f, Z]` is again tangent to `P`, and
  `iℏ R(Z, X_f) s = -Z(f) s` cancels the last term. This applies to the exact prequantum line
  `d + iθ/ℏ` with `σ = -dθ`
  (`TauCeti.SmoothTwoForm.isPolarizedSection_prequantumOperator_exactPrequantumConnection`).
* For a coisotropic distribution, such as a real polarization, the Hamiltonian vector field of a
  basic function `a` is tangent to `P`, so `Q_a` acts on polarized sections by multiplication by
  `a` (`TauCeti.SmoothTwoForm.prequantumOperator_eq_mul_of_mem_basicFunctions`).

## References

* M. Schottenloher, *Lecture Notes on Geometric Quantization*, version 15.6, Definition 10.1,
  p. 141, and Section 9.
* N. M. J. Woodhouse, *Geometric Quantization*, second edition, Oxford, 1992, Sections 5.4 and 8.4.
-/

public section

open Bundle TauCeti VectorField
open scoped ContDiff Manifold Topology

namespace CovariantDerivative

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)] [FiberBundle F V]

variable (cov : _root_.CovariantDerivative I F V) (P : Π x : M, Submodule 𝕜 (TangentSpace I x)) in
/-- A section `s` is **polarized** along the distribution `P`, or covariantly constant along `P`,
when `∇_Z s = 0` on `U` for every vector field `Z` which is smooth and tangent to `P` on an open
set `U`. -/
def IsPolarizedSection (s : Π x : M, V x) : Prop :=
  ∀ ⦃U : Set M⦄, IsOpen U → ∀ ⦃Z : Π x : M, TangentSpace I x⦄, CMDiff[U] ∞ (T% Z) →
    (∀ x ∈ U, Z x ∈ P x) → ∀ x ∈ U, cov s x (Z x) = 0

variable {cov : _root_.CovariantDerivative I F V} {P P' : Π x : M, Submodule 𝕜 (TangentSpace I x)}
  {s t : Π x : M, V x}

/-- The defining property of a polarized section. -/
theorem isPolarizedSection_iff : cov.IsPolarizedSection P s ↔
    ∀ ⦃U : Set M⦄, IsOpen U → ∀ ⦃Z : Π x : M, TangentSpace I x⦄, CMDiff[U] ∞ (T% Z) →
      (∀ x ∈ U, Z x ∈ P x) → ∀ x ∈ U, cov s x (Z x) = 0 :=
  Iff.rfl

/-- The covariant derivative of a polarized section along a local smooth field tangent to the
distribution vanishes. -/
theorem IsPolarizedSection.apply_eq_zero (hs : cov.IsPolarizedSection P s) {U : Set M}
    (hU : IsOpen U) {Z : Π x : M, TangentSpace I x} (hZ : CMDiff[U] ∞ (T% Z))
    (hZP : ∀ x ∈ U, Z x ∈ P x) {x : M} (hx : x ∈ U) : cov s x (Z x) = 0 :=
  hs hU hZ hZP x hx

/-- A section whose covariant derivative vanishes on every vector of the distribution is
polarized. -/
theorem isPolarizedSection_of_forall_mem (h : ∀ x, ∀ v ∈ P x, cov s x v = 0) :
    cov.IsPolarizedSection P s :=
  fun _ _ _ _ hZP x hx ↦ h x _ (hZP x hx)

/-- For a smooth distribution, the covariant derivative of a polarized section vanishes on every
vector of the distribution: each such vector extends to a local smooth field tangent to it. -/
theorem IsPolarizedSection.apply_eq_zero_of_mem {k : ℕ} (hP : IsContMDiffDistribution I ∞ k P)
    (hs : cov.IsPolarizedSection P s) {x : M} {v : TangentSpace I x} (hv : v ∈ P x) :
    cov s x v = 0 := by
  obtain ⟨U, hU, hxU, Z, hZ, hZP, hZx⟩ := hP.exists_contMDiffOn_apply_eq ⟨v, hv⟩
  simpa [hZx] using hs hU hZ hZP x hxU

/-- For a smooth distribution, a section is polarized exactly when its covariant derivative
vanishes on every vector of the distribution. -/
theorem isPolarizedSection_iff_forall_mem {k : ℕ} (hP : IsContMDiffDistribution I ∞ k P) :
    cov.IsPolarizedSection P s ↔ ∀ x, ∀ v ∈ P x, cov s x v = 0 :=
  ⟨fun hs _ _ hv ↦ hs.apply_eq_zero_of_mem hP hv, isPolarizedSection_of_forall_mem⟩

/-- A section polarized along `P` is polarized along every smaller distribution. -/
theorem IsPolarizedSection.mono (hs : cov.IsPolarizedSection P s) (h : ∀ x, P' x ≤ P x) :
    cov.IsPolarizedSection P' s :=
  fun _ hU _ hZ hZP x hx ↦ hs hU hZ (fun y hy ↦ h y (hZP y hy)) x hx

/-- Every section is polarized along the zero distribution. -/
@[simp]
theorem isPolarizedSection_bot : cov.IsPolarizedSection (fun _ ↦ ⊥) s :=
  isPolarizedSection_of_forall_mem fun _ _ hv ↦ by rw [(Submodule.mem_bot 𝕜).1 hv, map_zero]

/-- The sum of two differentiable polarized sections is polarized. -/
theorem IsPolarizedSection.add (hs : cov.IsPolarizedSection P s) (ht : cov.IsPolarizedSection P t)
    (hs' : MDiff (T% s)) (ht' : MDiff (T% t)) : cov.IsPolarizedSection P (s + t) := by
  intro U hU Z hZ hZP x hx
  rw [cov.isCovariantDerivativeOnUniv.add (hs' x) (ht' x), add_apply,
    hs hU hZ hZP x hx, ht hU hZ hZP x hx, add_zero]

/-- A constant multiple of a differentiable polarized section is polarized. -/
theorem IsPolarizedSection.const_smul (hs : cov.IsPolarizedSection P s) (hs' : MDiff (T% s))
    (a : 𝕜) : cov.IsPolarizedSection P (a • s) := by
  intro U hU Z hZ hZP x hx
  rw [cov.isCovariantDerivativeOnUniv.smul_const a (hs' x), smul_apply,
    hs hU hZ hZP x hx, smul_zero]

/-- The negative of a differentiable polarized section is polarized. -/
theorem IsPolarizedSection.neg (hs : cov.IsPolarizedSection P s) (hs' : MDiff (T% s)) :
    cov.IsPolarizedSection P (-s) := by
  simpa using hs.const_smul hs' (-1)

/-- The product of a basic function of `P` and a differentiable polarized section is polarized:
`∇_Z (a s) = a ∇_Z s + Z(a) s`, where `Z(a) = 0` for `Z` tangent to `P`. -/
theorem IsPolarizedSection.smul_of_mem_basicFunctions (hs : cov.IsPolarizedSection P s)
    (hs' : MDiff (T% s)) {a : C^∞⟮I, M; 𝕜⟯} (ha : a ∈ basicFunctions I P) :
    cov.IsPolarizedSection P (⇑a • s) := by
  intro U hU Z hZ hZP x hx
  rw [cov.isCovariantDerivativeOnUniv.leibniz (hs' x) (a.contMDiff.mdifferentiableAt (by simp)),
    add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, hs hU hZ hZP x hx,
    mvfderiv_apply_eq_zero_of_mem_basicFunctions ha (hZP x hx), smul_zero, zero_smul, add_zero]

variable [VectorBundle 𝕜 F V]

/-- The zero section is polarized. -/
@[simp]
theorem isPolarizedSection_zero : cov.IsPolarizedSection P 0 :=
  isPolarizedSection_of_forall_mem fun _ _ _ ↦ by simp

/-- The difference of two differentiable polarized sections is polarized. -/
theorem IsPolarizedSection.sub (hs : cov.IsPolarizedSection P s) (ht : cov.IsPolarizedSection P t)
    (hs' : MDiff (T% s)) (ht' : MDiff (T% t)) : cov.IsPolarizedSection P (s - t) := by
  simpa [sub_eq_add_neg] using hs.add (ht.neg ht') hs' (mdifferentiable_neg_section ht')

variable (cov P) in
/-- The differentiable sections polarized along `P`, as a `𝕜`-submodule of all sections. -/
def polarizedSections : Submodule 𝕜 (Π x : M, V x) where
  carrier := {s | MDiff (T% s) ∧ cov.IsPolarizedSection P s}
  add_mem' hs ht := ⟨mdifferentiable_add_section hs.1 ht.1, hs.2.add ht.2 hs.1 ht.1⟩
  zero_mem' := ⟨mdifferentiable_zeroSection 𝕜 V, isPolarizedSection_zero⟩
  smul_mem' a _ hs := ⟨mdifferentiable_smul_const_section hs.1, hs.2.const_smul hs.1 a⟩

/-- A section lies in `polarizedSections` exactly when it is differentiable and polarized. -/
@[simp]
theorem mem_polarizedSections_iff :
    s ∈ cov.polarizedSections P ↔ MDiff (T% s) ∧ cov.IsPolarizedSection P s :=
  Iff.rfl

end General

section NormedSpace

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {W : E → Type*} [TopologicalSpace (TotalSpace F W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)]
  [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul 𝕜 (W x)] [FiberBundle F W]
  {cov : _root_.CovariantDerivative 𝓘(𝕜, E) F W} {S : Submodule 𝕜 E} {s : Π x, W x}

/-- A section polarized along a constant submodule of a normed model space has zero covariant
derivative on every vector of that submodule, without a finite-dimensionality assumption. -/
theorem IsPolarizedSection.apply_eq_zero_of_mem_const
    (hs : cov.IsPolarizedSection (fun _ ↦ S) s) {x : E} {v : TangentSpace 𝓘(𝕜, E) x}
    (hv : v ∈ S) : cov s x v = 0 :=
  -- Every vector in the submodule extends to a constant smooth field tangent to it.
  hs.apply_eq_zero (Z := fun _ ↦ v) isOpen_univ
    (contMDiffOn_vectorSpace_iff_contDiffOn.2 contDiffOn_const) (fun _ _ ↦ hv) (Set.mem_univ x)

end NormedSpace

end CovariantDerivative

namespace TauCeti

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {cov : CovariantDerivative I ℂ (Trivial M ℂ)} {ℏ : ℝ}
  {P : Π x : M, Submodule ℝ (TangentSpace I x)} {f : M → ℝ} {s : M → ℂ}

/-- On the trivial complex line, a complex multiple of a polarized section is polarized when the
connection commutes with complex scalars. -/
theorem _root_.CovariantDerivative.IsPolarizedSection.complex_const_smul
    (hc : ∀ (c : ℂ) (t : M → ℂ), cov (c • t) = c • cov t) (hs : cov.IsPolarizedSection P s)
    (c : ℂ) : cov.IsPolarizedSection P (c • s) := by
  intro U hU Z hZ hZP x hx
  rw [hc, Pi.smul_apply, smul_apply, hs hU hZ hZP x hx, smul_zero]

variable (cov P) in
/-- On the trivial complex line, the differentiable sections polarized along `P` form a complex
vector space when the connection commutes with complex scalars. -/
noncomputable def _root_.CovariantDerivative.complexPolarizedSections
    (hc : ∀ (c : ℂ) (t : M → ℂ), cov (c • t) = c • cov t) : Submodule ℂ (M → ℂ) where
  toAddSubmonoid := (cov.polarizedSections P).toAddSubmonoid
  smul_mem' c _ hs := ⟨fun x ↦ Trivial.mdifferentiableAt_section_iff.2 <| by
    simpa only [Pi.smul_def, Pi.mul_def, smul_eq_mul] using
      mdifferentiableAt_const.mul (Trivial.mdifferentiableAt_section_iff.1 (hs.1 x)),
    hs.2.complex_const_smul hc c⟩

/-- A function lies in `complexPolarizedSections` exactly when it is differentiable and
polarized. -/
@[simp]
theorem _root_.CovariantDerivative.mem_complexPolarizedSections_iff
    (hc : ∀ (c : ℂ) (t : M → ℂ), cov (c • t) = c • cov t) :
    s ∈ cov.complexPolarizedSections P hc ↔
      MDifferentiable I 𝓘(ℝ, ℂ) s ∧ cov.IsPolarizedSection P s :=
  and_congr_left' (forall_congr' fun _ ↦ Trivial.mdifferentiableAt_section_iff)

variable [FiniteDimensional ℝ E]

/-- **Observables preserve polarized sections.** Let `σ` be nondegenerate, `ℏ ≠ 0`, and let `∇`
be a `C¹` connection on the trivial complex line which commutes with complex scalars and has
curvature `R(X, Y) s = -(i/ℏ) σ(X, Y) s`. If the Hamiltonian vector field of a smooth function
`f` preserves the distribution `P`, then the prequantum operator `Q_f = iℏ ∇_{X_f} + f` sends a
`C²` section polarized along `P` to a section polarized along `P`. -/
theorem isPolarizedSection_prequantumOperator (hσ : σ.IsNondegenerate) (hℏ : ℏ ≠ 0)
    [CovariantDerivative.ContMDiffCovariantDerivative cov 1]
    (hc : ∀ (c : ℂ) (t : M → ℂ), cov (c • t) = c • cov t)
    (hR : ∀ x, ∀ X Y : Π y : M, TangentSpace I y, MDiffAt (T% X) x → MDiffAt (T% Y) x →
      cov.curvatureOperator X Y s x = -(σ.val x ![X x, Y x] / ℏ) • (Complex.I * s x))
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfP : σ.PreservesDistribution P f)
    (hs : ContMDiff I 𝓘(ℝ, ℂ) 2 s) (hsP : cov.IsPolarizedSection P s) :
    cov.IsPolarizedSection P (σ.prequantumOperator cov ℏ f s) := by
  intro U hU Z hZ hZP x hx
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  set X := σ.hamiltonianVectorField f
  have hX : CMDiff ∞ (T% X) :=
    hσ.contMDiff_hamiltonianVectorField le_rfl (by simpa using hf)
  have hZat {y : M} (hy : y ∈ U) : CMDiffAt ∞ (T% Z) y := (hZ y hy).contMDiffAt (hU.mem_nhds hy)
  -- `∇_Z s` vanishes on the neighbourhood `U` of `x`, so its covariant derivative at `x` vanishes.
  have hZs : (fun y ↦ cov s y (Z y)) =ᶠ[𝓝 x] (0 : M → ℂ) :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ hsP hU hZ hZP y hy
  have hZs' : cov (fun y ↦ cov s y (Z y)) x = 0 :=
    cov.apply_eq_zero_of_notMem_closure <| by
      simpa [mem_closure_iff_frequently, Filter.EventuallyEq] using hZs
  -- `[Z, X_f] = -[X_f, Z]` is smooth and tangent to `P` on `U`, since `f` preserves `P`.
  have hbr : CMDiff[U] ∞ (T% (mlieBracket I X Z)) := fun y hy ↦
    (ContMDiffAt.mlieBracket_vectorField (m := ⊤) (n := ⊤) (hX y) (hZat hy)
      (by simp)).contMDiffWithinAt
  have hbrs : cov s x (mlieBracket I Z X x) = 0 := by
    rw [mlieBracket_swap_apply, map_neg, hsP hU hbr
      (fun y hy ↦ preservesDistribution_iff.1 hfP hU hZ hZP y hy) x hx,
      neg_zero]
  -- `σ(Z, X_f) = -σ(X_f, Z) = -Z(f)`.
  have hσZX : σ.val x ![Z x, X x] = -mvfderiv I f x (Z x) := by
    rw [← SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_swap,
      hσ.eval₂_hamiltonianVectorField]
  -- The curvature identity along `Z` and `X_f` therefore reduces to
  -- `∇_Z (∇_{X_f} s) = -(σ(Z, X_f)/ℏ) i s = (Z(f)/ℏ) i s`.
  have hcurv := hR x Z X ((hZat hx).mdifferentiableAt (by simp))
    ((hX x).mdifferentiableAt (by simp))
  rw [CovariantDerivative.curvatureOperator_apply, hZs', hbrs, hσZX] at hcurv
  simp only [zero_apply, sub_zero, Complex.real_smul] at hcurv
  rw [σ.covariantDerivative_prequantumOperator cov ℏ hc
    (hσ.contMDiff_hamiltonianVectorField (n := 1) (by simp)
      (hf.of_le (by simp))) (hf.of_le (by simp)) hs,
    hsP hU hZ hZP x hx, hcurv]
  have hℏ' : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hℏ
  push_cast
  field_simp
  linear_combination (mvfderiv I f x (Z x) : ℂ) * s x * Complex.I_sq

/-- **Observables preserve polarized sections of the exact prequantum line.** If `σ` is
nondegenerate, `σ = -dθ` and `ℏ ≠ 0`, then for a smooth function `f` whose Hamiltonian vector
field preserves the distribution `P`, the prequantum operator of the connection `d + iθ/ℏ` sends a
`C²` section polarized along `P` to a section polarized along `P`. -/
theorem isPolarizedSection_prequantumOperator_exactPrequantumConnection (hσ : σ.IsNondegenerate)
    (hℏ : ℏ ≠ 0) (θ : SmoothForm I M ℝ 1) (hθ : ∀ x, mextDeriv θ.val x = -σ.val x)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfP : σ.PreservesDistribution P f)
    (hs : ContMDiff I 𝓘(ℝ, ℂ) 2 s)
    (hsP : (exactPrequantumConnection θ ℏ).IsPolarizedSection P s) :
    (exactPrequantumConnection θ ℏ).IsPolarizedSection P
      (σ.prequantumOperator (exactPrequantumConnection θ ℏ) ℏ f s) :=
  isPolarizedSection_prequantumOperator hσ hℏ
    (fun c t ↦ exactPrequantumConnection_const_smul θ ℏ t c)
    (fun x _ _ hX hY ↦ curvatureOperator_exactPrequantumConnection_of_mextDeriv_eq_neg θ σ ℏ
      (hθ x) hX hY (hs x)) hf hfP hs hsP

/-- **Basic functions act on polarized sections by multiplication.** For a coisotropic
distribution `P` of a nondegenerate two-form, such as a real polarization, the Hamiltonian vector
field of a basic function `a` is tangent to `P`, so `Q_a s = a s` for every section `s` polarized
along `P`. -/
theorem prequantumOperator_eq_mul_of_mem_basicFunctions (hσ : σ.IsNondegenerate)
    (hP : ∀ x, (hσ.symplecticFormAt x).IsCoisotropic (P x)) {a : C^∞⟮I, M; ℝ⟯}
    (ha : a ∈ basicFunctions I P) (hsP : cov.IsPolarizedSection P s) (x : M) :
    σ.prequantumOperator cov ℏ a s x = a x * s x := by
  have hX : CMDiff ∞ (T% (σ.hamiltonianVectorField a)) :=
    hσ.contMDiff_hamiltonianVectorField le_rfl (by simpa using a.contMDiff)
  rw [prequantumOperator_def, hsP isOpen_univ hX.contMDiffOn
    (fun y _ ↦ IsNondegenerate.hamiltonianVectorField_mem_of_mem_basicFunctions (hP y) ha) x
    trivial, mul_zero, zero_add]

end SmoothTwoForm

end TauCeti
