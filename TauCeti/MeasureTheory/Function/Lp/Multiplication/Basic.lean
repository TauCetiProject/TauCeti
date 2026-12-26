/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
public import TauCeti.MeasureTheory.Function.Lp.ContinuousFunctions
public import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
import TauCeti.MeasureTheory.Function.Lp.Holder
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Multiplication operators on `Lᵖ`

An essentially bounded scalar function `a : Lp 𝕜 ∞ μ` acts on `Lp E p μ` (`1 ≤ p ≤ ∞`) by
pointwise scalar multiplication. This file bundles that action as
`MeasureTheory.Lp.multiplicationOperator a` and records its algebraic, adjoint, pullback, and norm
properties. Because the operator is built directly from heterogeneous `Lp` scalar multiplication
via `LinearMap.mkContinuous`, the definition and algebraic identities require only `[NormedField 𝕜]`
(without `[NontriviallyNormedField 𝕜]`).

Composition multiplies the symbols (`multiplicationOperator_comp_multiplicationOperator`), so
multiplication by `a` inverts multiplication by `b` when `a b = 1` almost everywhere
(`multiplicationOperator_multiplicationOperator_apply_of_mul_ae_eq_one`).

Over a nontrivially normed field `𝕜` on a sigma-finite measure space with nontrivial fiber `E`, the
operator norm on `Lp E p μ` equals the `L∞` norm `‖a‖` (`norm_multiplicationOperator`). On
`Lp E 2 μ` for a complete inner-product space `E` over `𝕜` (`[RCLike 𝕜]`), the Hilbert adjoint of
multiplication by `a` is multiplication by `star a` (`adjoint_multiplicationOperator`), so
multiplication by a self-adjoint `a` is self-adjoint (`isSelfAdjoint_multiplicationOperator`), and
this gives a unital ⋆-algebra homomorphism `MeasureTheory.Lp.multiplicationStarAlgHom`. The
underlying identity `⟪a f, g⟫ = ⟪f, (star a) g⟫` needs no completeness
(`inner_multiplicationOperator_left`).
Pointwise conjugation satisfies `star (a f) = (star a) (star f)` on every `Lᵖ`
(`star_multiplicationOperator`).

For a measurable set `s`, multiplication by the class `TauCeti.linftyIndicator μ 𝕜 s hs` of its
indicator agrees with `MeasureTheory.Lp.indicatorMultiplication 𝕜 p hs`
(`multiplicationOperator_linftyIndicator`), which commutes with every `multiplicationOperator a`
(`commute_multiplicationOperator_indicatorMultiplication`).

A function `f` continuous and bounded on a measurable set `s` has a class
`TauCeti.linftyOfContinuousOn μ hf hs hC` in `L∞(μ.restrict s)`, and multiplication by it acts by
`x ↦ f x • g x` (`multiplicationOperator_linftyOfContinuousOn_ae`). For `|f| ≤ 1` on `s` it does
not increase the norm (`norm_multiplicationOperator_linftyOfContinuousOn_apply_le`), and
multiplications by two functions summing to one on `s` add up to the identity
(`multiplicationOperator_linftyOfContinuousOn_add_eq_one`). The interpolation
`x ↦ (1 - f x) • g x + f x • g' x` of two `L∞` classes by such an `f` is again an `L∞` class
(`exists_ae_eq_one_sub_smul_add_smul`). Multiplication by `a` commutes
with composition by a continuous linear map (`ContinuousLinearMap.compLpL_multiplicationOperator`).

On a compact space with a finite measure `μ`, a continuous function `f` acts on `L²(μ; E)` by the
multiplication operator of its class in `L∞(μ)`; this is the multiplication representation
`TauCeti.continuousMapMultiplication μ : C(X, 𝕜) →⋆ₐ[𝕜] (L²(μ; E) →L[𝕜] L²(μ; E))`, acting
pointwise almost everywhere (`TauCeti.coeFn_continuousMapMultiplication`).

## References

* M. Takesaki, *Theory of Operator Algebras I*, Springer, 2002, Chapter III, §1.
* R. V. Kadison and J. R. Ringrose, *Fundamentals of the Theory of Operator Algebras I*,
  Academic Press, 1983, Example 5.1.6.
-/

public section

noncomputable section

open scoped ENNReal ComplexInnerProductSpace InnerProductSpace

open MeasureTheory

namespace TauCeti

variable {α F : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
  [NormedAddCommGroup F] [SecondCountableTopologyEither α F] {f : α → F} {s : Set α}

variable (μ : Measure α) in
/-- The class in `L∞(μ.restrict s)` of a function continuous and bounded on a measurable set `s`. -/
def linftyOfContinuousOn (hf : ContinuousOn f s) (hs : MeasurableSet s)
    (hC : ∃ C, ∀ x ∈ s, ‖f x‖ ≤ C) : Lp F ∞ (μ.restrict s) :=
  (hf.memLp_top_restrict_of_bound hs _ hC.choose_spec).toLp f

/-- The class `TauCeti.linftyOfContinuousOn μ hf hs hC` is almost everywhere `f` on `s`. -/
theorem coeFn_linftyOfContinuousOn {μ : Measure α} (hf : ContinuousOn f s) (hs : MeasurableSet s)
    (hC : ∃ C, ∀ x ∈ s, ‖f x‖ ≤ C) : linftyOfContinuousOn μ hf hs hC =ᵐ[μ.restrict s] f :=
  MemLp.coeFn_toLp _

end TauCeti

namespace MeasureTheory.Lp

open ContinuousLinearMap

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

section NormedSpace

variable {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Pointwise scalar multiplication by an essentially bounded symbol `a : Lp 𝕜 ∞ μ`, as a
continuous linear operator on `Lp E p μ` (`1 ≤ p ≤ ∞`). -/
def multiplicationOperator (a : Lp 𝕜 ∞ μ) : Lp E p μ →L[𝕜] Lp E p μ :=
  LinearMap.mkContinuous
    { toFun f := a • f
      map_add' := Lp.add_smul a
      map_smul' c f := (Lp.smul_comm c a f).symm }
    ‖a‖ (Lp.norm_smul_le a)

/-- Applying the multiplication operator is heterogeneous `Lp` scalar multiplication. -/
theorem multiplicationOperator_apply (a : Lp 𝕜 ∞ μ) (f : Lp E p μ) :
    multiplicationOperator a f = a • f :=
  (rfl)

/-- The multiplication operator acts by pointwise scalar multiplication almost everywhere. -/
theorem multiplicationOperator_ae (a : Lp 𝕜 ∞ μ) (f : Lp E p μ) :
    multiplicationOperator a f =ᵐ[μ] fun x ↦ a x • f x :=
  coeFn_lpSMul a f

/-- Multiplication by `a` changes the `Lᵖ` norm by at most `‖a‖ * ‖f‖`. -/
theorem norm_multiplicationOperator_apply_le (a : Lp 𝕜 ∞ μ) (f : Lp E p μ) :
    ‖multiplicationOperator a f‖ ≤ ‖a‖ * ‖f‖ :=
  Lp.norm_smul_le a f

@[simp]
theorem multiplicationOperator_zero :
    multiplicationOperator (E := E) (p := p) (0 : Lp 𝕜 ∞ μ) = 0 :=
  ContinuousLinearMap.ext fun f ↦ Lp.zero_smul 𝕜 ∞ f

/-- Multiplication operators depend additively on their symbols. -/
@[simp]
theorem multiplicationOperator_add (a b : Lp 𝕜 ∞ μ) :
    multiplicationOperator (E := E) (p := p) (a + b) =
      multiplicationOperator a + multiplicationOperator b :=
  ContinuousLinearMap.ext fun f ↦ Lp.smul_add a b f

@[simp]
theorem multiplicationOperator_neg (a : Lp 𝕜 ∞ μ) :
    multiplicationOperator (E := E) (p := p) (-a) = -multiplicationOperator a :=
  ContinuousLinearMap.ext fun f ↦ Lp.neg_smul a f

@[simp]
theorem multiplicationOperator_sub (a b : Lp 𝕜 ∞ μ) :
    multiplicationOperator (E := E) (p := p) (a - b) =
      multiplicationOperator a - multiplicationOperator b := by
  rw [sub_eq_add_neg, multiplicationOperator_add, multiplicationOperator_neg, sub_eq_add_neg]

/-- Multiplication operators depend linearly on their symbols. -/
@[simp]
theorem multiplicationOperator_smul (c : 𝕜) (a : Lp 𝕜 ∞ μ) :
    multiplicationOperator (E := E) (p := p) (c • a) = c • multiplicationOperator a :=
  ContinuousLinearMap.ext fun f ↦ Lp.smul_assoc c a f

/-- Composing multiplication operators multiplies their symbols in the same order. -/
theorem multiplicationOperator_comp_multiplicationOperator (a b : Lp 𝕜 ∞ μ) :
    multiplicationOperator (E := E) (p := p) a ∘L multiplicationOperator b =
      multiplicationOperator (a * b) := by
  ext f
  filter_upwards [multiplicationOperator_ae a (multiplicationOperator b f),
    multiplicationOperator_ae b f,
    multiplicationOperator_ae (a * b) f,
    coeFn_mul a b] with x ha hb hab hsmul
  simp only [comp_apply, ha, hb, hab, hsmul, Pi.mul_apply, smul_smul]

/-- Multiplication by `b` and then by `a` is the identity when `a b = 1` almost everywhere. -/
theorem multiplicationOperator_multiplicationOperator_apply_of_mul_ae_eq_one {a b : Lp 𝕜 ∞ μ}
    (hab : ⇑a * ⇑b =ᵐ[μ] 1) (f : Lp E p μ) :
    multiplicationOperator a (multiplicationOperator b f) = f := by
  refine Lp.ext ?_
  filter_upwards [multiplicationOperator_ae a (multiplicationOperator b f),
    multiplicationOperator_ae b f, hab] with x ha hb hx
  rw [ha, hb, smul_smul, ← Pi.mul_apply, hx, Pi.one_apply, one_smul]

/-- Multiplication operators commute with each other. -/
theorem commute_multiplicationOperator (a b : Lp 𝕜 ∞ μ) :
    Commute (multiplicationOperator (E := E) (p := p) a) (multiplicationOperator b) := by
  refine (commute_iff_eq _ _).2 (ContinuousLinearMap.ext fun f ↦ Lp.ext ?_)
  filter_upwards [multiplicationOperator_ae a (multiplicationOperator b f),
    multiplicationOperator_ae b f, multiplicationOperator_ae b (multiplicationOperator a f),
    multiplicationOperator_ae a f] with x hab hb hba ha
  simp only [mul_apply_eq_comp, hab, hb, hba, ha, smul_smul, mul_comm]

/-- Multiplication by a symbol of norm one almost everywhere preserves the `Lᵖ` norm. -/
theorem norm_multiplicationOperator_apply_of_ae_norm_eq_one {u : Lp 𝕜 ∞ μ}
    (hu : ∀ᵐ x ∂μ, ‖u x‖ = 1) (f : Lp E p μ) :
    ‖multiplicationOperator u f‖ = ‖f‖ := by
  have h : ∀ᵐ x ∂μ, ‖multiplicationOperator u f x‖ = ‖f x‖ := by
    filter_upwards [multiplicationOperator_ae u f, hu] with x hx hux
    rw [hx, norm_smul, hux, one_mul]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ hx ↦ hx.le))
    (Lp.norm_le_norm_of_ae_le (h.mono fun _ hx ↦ hx.ge))

/-- A symbol equal almost everywhere to a constant acts by scalar multiplication. -/
theorem multiplicationOperator_of_ae_eq_const {a : Lp 𝕜 ∞ μ} {c : 𝕜}
    (ha : a =ᵐ[μ] fun _ ↦ c) :
    multiplicationOperator (E := E) (p := p) a = c • ContinuousLinearMap.id 𝕜 (Lp E p μ) := by
  ext f
  filter_upwards [multiplicationOperator_ae a f, Lp.coeFn_smul c f, ha] with x h hf ha'
  simp [h, hf, ha']

/-- Multiplication by the unit `1 : Lp 𝕜 ∞ μ` is the identity operator on `Lᵖ`. -/
@[simp]
theorem multiplicationOperator_one :
    multiplicationOperator (E := E) (p := p) (1 : Lp 𝕜 ∞ μ) = 1 := by
  have h := multiplicationOperator_of_ae_eq_const (E := E) (p := p) (c := (1 : 𝕜))
    (coeFn_one (E := 𝕜) (μ := μ))
  rwa [one_smul, ← ContinuousLinearMap.one_def] at h

/-- The scalar embedding into `L∞` acts on `Lᵖ` by scalar multiplication. -/
@[simp]
theorem multiplicationOperator_algebraMap (c : 𝕜) :
    multiplicationOperator (E := E) (p := p) (algebraMap 𝕜 (Lp 𝕜 ∞ μ) c) =
      c • ContinuousLinearMap.id 𝕜 (Lp E p μ) := by
  apply multiplicationOperator_of_ae_eq_const
  simpa only [Algebra.algebraMap_self_apply] using coeFn_algebraMap (R := 𝕜) (μ := μ) c

@[simp]
theorem multiplicationOperator_const [IsFiniteMeasure μ] (c : 𝕜) :
    multiplicationOperator (E := E) (p := p) (Lp.const ∞ μ c) =
      c • ContinuousLinearMap.id 𝕜 (Lp E p μ) :=
  multiplicationOperator_of_ae_eq_const (Lp.coeFn_const (μ := μ) ∞ c)

/-- Precomposition along a measure-preserving map intertwines `multiplicationOperator`. -/
@[simp]
theorem compMeasurePreserving_multiplicationOperator_apply {β : Type*} [MeasurableSpace β]
    {ν : Measure β} {g : α → β} (hg : MeasurePreserving g μ ν) (a : Lp 𝕜 ∞ ν) (f : Lp E p ν) :
    compMeasurePreserving g hg (multiplicationOperator a f) =
      multiplicationOperator (compMeasurePreserving g hg a) (compMeasurePreserving g hg f) := by
  refine Lp.ext (((coeFn_compMeasurePreserving _ hg).trans
    (hg.quasiMeasurePreserving.ae_eq_comp (multiplicationOperator_ae a f))).trans ?_)
  filter_upwards [multiplicationOperator_ae (compMeasurePreserving g hg a)
      (compMeasurePreserving g hg f),
    coeFn_compMeasurePreserving a hg, coeFn_compMeasurePreserving f hg] with x h₃ ha hf
  rw [Function.comp_apply, h₃, ha, hf, Function.comp_apply, Function.comp_apply]

end NormedSpace

section Holder

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- On scalar `Lᵖ` (`1 ≤ p ≤ ∞`), `multiplicationOperator` agrees with the Hölder operator built
from `ContinuousLinearMap.mul 𝕜 𝕜`. -/
theorem holderL_mul_eq_multiplicationOperator :
    ⇑((ContinuousLinearMap.mul 𝕜 𝕜).holderL μ ∞ p p) =
      multiplicationOperator (E := 𝕜) (p := p) (μ := μ) := by
  funext a
  ext f
  rw [ContinuousLinearMap.holderL_apply_apply, ContinuousLinearMap.holder_mul_eq_smul,
    multiplicationOperator_apply]

end Holder

section Indicator

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : Set α}

/-- Multiplication by the `L∞` indicator `TauCeti.linftyIndicator μ 𝕜 s hs` agrees with
`MeasureTheory.Lp.indicatorMultiplication 𝕜 p hs`. -/
@[simp]
theorem multiplicationOperator_linftyIndicator (hs : MeasurableSet s) :
    multiplicationOperator (E := E) (p := p) (TauCeti.linftyIndicator μ 𝕜 s hs) =
      indicatorMultiplication 𝕜 p hs :=
  ContinuousLinearMap.ext fun f ↦
    (multiplicationOperator_apply _ _).trans (indicatorMultiplication_apply hs f).symm

/-- Multiplication by an `L∞` class commutes with indicator multiplication. -/
theorem commute_multiplicationOperator_indicatorMultiplication (a : Lp 𝕜 ∞ μ)
    (hs : MeasurableSet s) :
    Commute (multiplicationOperator (E := E) (p := p) a) (indicatorMultiplication 𝕜 p hs) := by
  rw [← multiplicationOperator_linftyIndicator hs]
  exact commute_multiplicationOperator a _

end Indicator

section ContinuousOn

variable {X E : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure X}
  {f : X → ℝ} {s : Set X}

/-- Multiplication by the class `TauCeti.linftyOfContinuousOn μ hf hs hC` of `f` acts by
`x ↦ f x • g x`. -/
theorem multiplicationOperator_linftyOfContinuousOn_ae (hf : ContinuousOn f s)
    (hs : MeasurableSet s) (hC : ∃ C, ∀ x ∈ s, ‖f x‖ ≤ C) (g : Lp E p (μ.restrict s)) :
    multiplicationOperator (TauCeti.linftyOfContinuousOn μ hf hs hC) g
      =ᵐ[μ.restrict s] fun x ↦ f x • g x := by
  filter_upwards [multiplicationOperator_ae (TauCeti.linftyOfContinuousOn μ hf hs hC) g,
    TauCeti.coeFn_linftyOfContinuousOn (μ := μ) hf hs hC] with x hx h₁
  rw [hx, h₁]

/-- Multiplication by the class of a function bounded by one on `s` does not increase the norm. -/
theorem norm_multiplicationOperator_linftyOfContinuousOn_apply_le (hf : ContinuousOn f s)
    (hs : MeasurableSet s) (hC : ∃ C, ∀ x ∈ s, ‖f x‖ ≤ C) (h₁ : ∀ x ∈ s, ‖f x‖ ≤ 1)
    (g : Lp E p (μ.restrict s)) :
    ‖multiplicationOperator (TauCeti.linftyOfContinuousOn μ hf hs hC) g‖ ≤ ‖g‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [multiplicationOperator_linftyOfContinuousOn_ae hf hs hC g, ae_restrict_mem hs]
    with x hx hxs
  rw [hx, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (h₁ x hxs)

/-- Multiplications by the classes of two functions summing to one on `s` add up to the
identity. -/
theorem multiplicationOperator_linftyOfContinuousOn_add_eq_one {g : X → ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) (hs : MeasurableSet s)
    (hCf : ∃ C, ∀ x ∈ s, ‖f x‖ ≤ C) (hCg : ∃ C, ∀ x ∈ s, ‖g x‖ ≤ C)
    (h : ∀ x ∈ s, f x + g x = 1) :
    multiplicationOperator (E := E) (p := p) (TauCeti.linftyOfContinuousOn μ hf hs hCf) +
      multiplicationOperator (TauCeti.linftyOfContinuousOn μ hg hs hCg) = 1 := by
  ext u : 1
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (multiplicationOperator (TauCeti.linftyOfContinuousOn μ hf hs hCf) u)
      (multiplicationOperator (TauCeti.linftyOfContinuousOn μ hg hs hCg) u),
    multiplicationOperator_linftyOfContinuousOn_ae hf hs hCf u,
    multiplicationOperator_linftyOfContinuousOn_ae hg hs hCg u, ae_restrict_mem hs]
    with x hx h₁ h₂ hxs
  rw [add_apply, hx, Pi.add_apply, h₁, h₂, ← add_smul, h x hxs, one_smul,
    one_apply_eq_self]

/-- The interpolation `x ↦ (1 - f x) • g x + f x • g' x` of two essentially bounded functions by a
function `f` continuous and bounded on `s` has a class in `L∞(μ.restrict s)`. -/
theorem exists_ae_eq_one_sub_smul_add_smul {g g' : X → E} {a a' : Lp E ∞ (μ.restrict s)}
    (ha : a =ᵐ[μ.restrict s] g) (ha' : a' =ᵐ[μ.restrict s] g') (hf : ContinuousOn f s)
    (hs : MeasurableSet s) (hC : ∃ C, ∀ x ∈ s, ‖f x‖ ≤ C) :
    ∃ b : Lp E ∞ (μ.restrict s), b =ᵐ[μ.restrict s] fun x ↦ (1 - f x) • g x + f x • g' x := by
  have hC' : ∃ C, ∀ x ∈ s, ‖1 - f x‖ ≤ C := by
    obtain ⟨C, hC⟩ := hC
    exact ⟨1 + C, fun x hx ↦ (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hC x hx])⟩
  have hf' : ContinuousOn (fun x ↦ 1 - f x) s := continuousOn_const.sub hf
  refine ⟨multiplicationOperator (TauCeti.linftyOfContinuousOn μ hf' hs hC') a +
    multiplicationOperator (TauCeti.linftyOfContinuousOn μ hf hs hC) a', ?_⟩
  filter_upwards [Lp.coeFn_add
      (multiplicationOperator (TauCeti.linftyOfContinuousOn μ hf' hs hC') a)
      (multiplicationOperator (TauCeti.linftyOfContinuousOn μ hf hs hC) a'),
    multiplicationOperator_linftyOfContinuousOn_ae hf' hs hC' a,
    multiplicationOperator_linftyOfContinuousOn_ae hf hs hC a', ha, ha'] with x h h₁ h₂ h₃ h₄
  rw [h, Pi.add_apply, h₁, h₂, h₃, h₄]

end ContinuousOn

section CompLpL

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Composition with a continuous linear map commutes with multiplication by an `L∞` class. -/
theorem _root_.ContinuousLinearMap.compLpL_multiplicationOperator (L : E →L[𝕜] F)
    (a : Lp 𝕜 ∞ μ) (g : Lp E p μ) :
    L.compLpL p μ (multiplicationOperator a g) = multiplicationOperator a (L.compLpL p μ g) := by
  refine Lp.ext ?_
  filter_upwards [L.coeFn_compLpL (multiplicationOperator a g), multiplicationOperator_ae a g,
    multiplicationOperator_ae a (L.compLpL p μ g), L.coeFn_compLpL g] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, map_smul]

end CompLpL

section InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- On `L²`, multiplication by `a` moves to the other side of the inner product as multiplication
by `star a`: `⟪a f, g⟫ = ⟪f, (star a) g⟫`. No completeness of `E` is needed. -/
theorem inner_multiplicationOperator_left (a : Lp 𝕜 ∞ μ) (f g : Lp E 2 μ) :
    ⟪multiplicationOperator a f, g⟫_𝕜 = ⟪f, multiplicationOperator (star a) g⟫_𝕜 := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [multiplicationOperator_ae a f, multiplicationOperator_ae (star a) g,
    Lp.coeFn_star a] with x hf hg ha
  simp [hf, hg, ha, inner_smul_left, inner_smul_right]

/-- On `L²`, the adjoint of multiplication by `a` is multiplication by `star a`. -/
@[simp]
theorem adjoint_multiplicationOperator [CompleteSpace E] (a : Lp 𝕜 ∞ μ) :
    ContinuousLinearMap.adjoint (𝕜 := 𝕜) (E := Lp E 2 μ) (F := Lp E 2 μ)
      (multiplicationOperator (E := E) (p := 2) a) =
      multiplicationOperator (E := E) (p := 2) (star a) :=
  ((eq_adjoint_iff _ _).2 fun f g ↦ by rw [inner_multiplicationOperator_left, star_star]).symm

/-- On `L²`, multiplication by a self-adjoint `a`, that is, by an almost everywhere real-valued
essentially bounded function, is self-adjoint. -/
theorem isSelfAdjoint_multiplicationOperator [CompleteSpace E] {a : Lp 𝕜 ∞ μ}
    (ha : IsSelfAdjoint a) : IsSelfAdjoint (multiplicationOperator (E := E) (p := 2) a) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_multiplicationOperator, ha.star_eq]

/-- Pointwise conjugation of a product: `star (a f) = (star a) (star f)` on `Lᵖ`. -/
theorem star_multiplicationOperator {p : ℝ≥0∞} [Fact (1 ≤ p)] (a : Lp 𝕜 ∞ μ) (f : Lp 𝕜 p μ) :
    star (multiplicationOperator a f) = multiplicationOperator (star a) (star f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_star (multiplicationOperator a f), multiplicationOperator_ae a f,
    multiplicationOperator_ae (star a) (star f), coeFn_star a, coeFn_star f]
    with x h₁ h₂ h₃ h₄ h₅
  rw [h₁, Pi.star_apply, h₂, h₃, h₄, h₅, Pi.star_apply, Pi.star_apply, smul_eq_mul, smul_eq_mul,
    star_mul']

/-- Pointwise multiplication by essentially bounded scalar functions, bundled as a unital
⋆-algebra homomorphism into the bounded operators on `L²`. -/
def multiplicationStarAlgHom (μ : Measure α) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] : Lp 𝕜 ∞ μ →⋆ₐ[𝕜] (Lp E 2 μ →L[𝕜] Lp E 2 μ) where
  toFun := multiplicationOperator
  map_one' := multiplicationOperator_one
  map_mul' a b := by
    rw [← multiplicationOperator_comp_multiplicationOperator, ContinuousLinearMap.mul_def]
  map_zero' := multiplicationOperator_zero
  map_add' := multiplicationOperator_add
  commutes' c := by
    rw [multiplicationOperator_algebraMap, Algebra.algebraMap_eq_smul_one,
      ContinuousLinearMap.one_def]
  map_star' a := by
    rw [ContinuousLinearMap.star_eq_adjoint, adjoint_multiplicationOperator]

@[simp]
theorem multiplicationStarAlgHom_apply [CompleteSpace E] (a : Lp 𝕜 ∞ μ) :
    multiplicationStarAlgHom μ E a = multiplicationOperator (E := E) a := by
  rw [multiplicationStarAlgHom]; rfl

/-- The range of `multiplicationStarAlgHom μ E` as a set equals the range of
`multiplicationOperator (E := E) (p := 2) (μ := μ)`. -/
theorem coe_range_multiplicationStarAlgHom (μ : Measure α) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] :
    ((multiplicationStarAlgHom (𝕜 := 𝕜) μ E).range : Set (Lp E 2 μ →L[𝕜] Lp E 2 μ)) =
      Set.range (multiplicationOperator (E := E) (p := 2) (μ := μ)) :=
  Set.ext fun _ ↦
    ⟨fun ⟨a, ha⟩ ↦ ⟨a, multiplicationStarAlgHom_apply (E := E) a ▸ ha⟩,
      fun ⟨a, ha⟩ ↦ ⟨a, (multiplicationStarAlgHom_apply (E := E) a).symm ▸ ha⟩⟩

/-- Conjugating `multiplicationOperator a` by the `L²` unitary equivalence induced by an
almost-everywhere inverse pair of measure-preserving maps yields multiplication by the `L∞`
pullback `compMeasurePreserving f hf a`. -/
@[simp]
theorem conjStarAlgEquiv_compMeasurePreservingₗᵢEquiv_multiplicationOperator [CompleteSpace E]
    {β : Type*} [MeasurableSpace β] {ν : Measure β} {f : α → β} {g : β → α}
    (hf : MeasurePreserving f μ ν) (hg : MeasurePreserving g ν μ) (hfg : f ∘ g =ᵐ[ν] id)
    (a : Lp 𝕜 ∞ ν) :
    (compMeasurePreservingₗᵢEquiv 𝕜 (E := E) (p := 2) hf hg hfg).conjStarAlgEquiv
        (multiplicationOperator (E := E) a) =
      multiplicationOperator (E := E) (compMeasurePreserving f hf a) := by
  ext h : 1
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, compMeasurePreservingₗᵢEquiv_apply,
    compMeasurePreserving_multiplicationOperator_apply,
    ← compMeasurePreservingₗᵢEquiv_apply 𝕜 (E := E) (p := 2) hf hg hfg,
    LinearIsometryEquiv.apply_symm_apply]

end InnerProductSpace

section ExactNorm

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Over a nontrivially normed field, the operator norm of multiplication by `a` on `Lᵖ` is at
most its `L∞` norm. -/
theorem norm_multiplicationOperator_le (a : Lp 𝕜 ∞ μ) :
    ‖multiplicationOperator (E := E) (p := p) a‖ ≤ ‖a‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg a) _

/-- If `0 < c` and `c ≤ ‖a‖` almost everywhere on `s`, then multiplication by `a` scales the `Lᵖ`
norm of a constant indicator of `s` by at least `c`. -/
private theorem mul_norm_indicatorConstLp_le {a : Lp 𝕜 ∞ μ} {c : ℝ} (hc_pos : 0 < c)
    {s : Set α} (hs : MeasurableSet s) (hs_top : μ s ≠ ∞) (ha : ∀ᵐ x ∂μ, x ∈ s → c ≤ ‖a x‖)
    (v : E) :
    c * ‖indicatorConstLp p hs.nullMeasurableSet hs_top v‖ ≤
      ‖multiplicationOperator a (indicatorConstLp p hs.nullMeasurableSet hs_top v)‖ := by
  set f := indicatorConstLp p hs.nullMeasurableSet hs_top v
  refine (le_inv_mul_iff₀ hc_pos).1 (Lp.norm_le_mul_norm_of_ae_le_mul ?_)
  filter_upwards [multiplicationOperator_ae a f,
    indicatorConstLp_coeFn (p := p) (hs := hs.nullMeasurableSet) (hμs := hs_top) (c := v), ha]
    with x hmul hf hax
  rw [hmul, hf]
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx, norm_smul]
    exact (le_inv_mul_iff₀ hc_pos).2 (mul_le_mul_of_nonneg_right (hax hx) (norm_nonneg v))
  · simp [Set.indicator_of_notMem hx]

/-- On a sigma-finite measure space over a nontrivially normed field, the operator norm of
multiplication by `a` on `Lp E p μ` (`1 ≤ p ≤ ∞`) with values in a nontrivial space `E` is
exactly the `L∞` norm of `a`. -/
@[simp]
theorem norm_multiplicationOperator [SigmaFinite μ] [Nontrivial E] (a : Lp 𝕜 ∞ μ) :
    ‖multiplicationOperator (E := E) (p := p) a‖ = ‖a‖ := by
  apply le_antisymm (norm_multiplicationOperator_le a)
  by_contra hle
  set c := (‖multiplicationOperator (E := E) (p := p) a‖ + ‖a‖) / 2 with hc_def
  have hop_lt_c : ‖multiplicationOperator (E := E) (p := p) a‖ < c := by linarith [hc_def]
  have hc_pos : 0 < c := (norm_nonneg _).trans_lt hop_lt_c
  have hc_lt : c < ‖a‖ := by linarith [hc_def]
  have ha_meas := Lp.aestronglyMeasurable a
  set s := {x | c < ‖ha_meas.mk a x‖}
  have hs : MeasurableSet s :=
    measurableSet_lt measurable_const ha_meas.stronglyMeasurable_mk.norm.measurable
  have hs_ae : s =ᵐ[μ] {x | c < ‖a x‖} :=
    Filter.eventuallyEqSet_iff.2 (ha_meas.ae_eq_mk.symm.mono fun x hx ↦ by dsimp [s]; rw [hx])
  have hμs : μ s ≠ 0 := by
    rw [measure_congr hs_ae]
    exact measure_lt_norm_ne_zero hc_pos.le hc_lt
  obtain ⟨t, ht, hts, hμt_pos, hμt_top⟩ :=
    Measure.exists_subset_measure_lt_top hs (pos_iff_ne_zero.mpr hμs)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  set f := indicatorConstLp p ht.nullMeasurableSet hμt_top.ne v
  have hf_pos : 0 < ‖f‖ :=
    norm_pos_iff.2 fun hf0 ↦ (TauCeti.indicatorConstLp_eq_zero_iff.1 hf0).elim hμt_pos.ne' hv
  have hcancel : c * ‖f‖ ≤ ‖multiplicationOperator (E := E) (p := p) a‖ * ‖f‖ :=
    (mul_norm_indicatorConstLp_le hc_pos ht hμt_top.ne
      (ha_meas.ae_eq_mk.mono fun _ hmk hx ↦ by rw [hmk]; exact le_of_lt (hts hx)) v).trans
      (le_opNorm _ _)
  exact (not_le_of_gt hop_lt_c) (le_of_mul_le_mul_right hcancel hf_pos)

/-- On a sigma-finite measure space, `multiplicationOperator` is an isometry into the bounded
operators on `Lᵖ` (`1 ≤ p ≤ ∞`) with values in a nontrivial space. -/
theorem isometry_multiplicationOperator [SigmaFinite μ] [Nontrivial E] :
    Isometry (multiplicationOperator (𝕜 := 𝕜) (E := E) (p := p) (μ := μ)) := by
  refine Isometry.of_dist_eq fun a b ↦ ?_
  rw [_root_.dist_eq_norm, _root_.dist_eq_norm, ← multiplicationOperator_sub,
    norm_multiplicationOperator]

/-- On a sigma-finite measure space, `multiplicationOperator` is injective on `L∞` whenever the
target fibre `E` is nontrivial. -/
theorem multiplicationOperator_injective [SigmaFinite μ] [Nontrivial E] :
    Function.Injective (multiplicationOperator (𝕜 := 𝕜) (E := E) (p := p) (μ := μ)) :=
  (isometry_multiplicationOperator (𝕜 := 𝕜) (E := E) (p := p) (μ := μ)).injective

@[simp]
theorem multiplicationOperator_inj [SigmaFinite μ] [Nontrivial E] {a b : Lp 𝕜 ∞ μ} :
    multiplicationOperator (E := E) (p := p) a = multiplicationOperator (E := E) (p := p) b ↔
      a = b :=
  (multiplicationOperator_injective (𝕜 := 𝕜) (E := E) (p := p) (μ := μ)).eq_iff

end ExactNorm

section LocalFaithfulness

variable {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- An `L∞` symbol supported on a finite-measure measurable set `s` whose multiplication operator
on `Lp E p μ` (for a nontrivial space `E` and `1 ≤ p ≤ ∞`) vanishes is zero in `Lp 𝕜 ∞ μ`
(with no `SigmaFinite` hypothesis on `μ`). -/
theorem eq_zero_of_mul_linftyIndicator_eq_self_of_multiplicationOperator_eq_zero
    [Nontrivial E] {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) {a : Lp 𝕜 ∞ μ}
    (hsupp : a * TauCeti.linftyIndicator μ 𝕜 s hs = a)
    (hzero : multiplicationOperator (E := E) (p := p) a = 0) : a = 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have happly : multiplicationOperator (E := E) (p := p) a
      (indicatorConstLp p hs.nullMeasurableSet hμs v) = 0 := by
    rw [hzero, zero_apply]
  refine Lp.eq_zero_iff_ae_eq_zero.mpr ?_
  filter_upwards [(Lp.ext_iff.mp hsupp.symm).trans (Lp.coeFn_mul a _),
    TauCeti.coeFn_linftyIndicator (μ := μ) (R := 𝕜) hs,
    (multiplicationOperator_ae a (indicatorConstLp p hs.nullMeasurableSet hμs v)).symm.trans
      ((Lp.ext_iff.mp happly).trans (Lp.coeFn_zero E p μ)),
    indicatorConstLp_coeFn (p := p) (hs := hs.nullMeasurableSet) (hμs := hμs) (c := v)]
    with x hmul hsx h0 hind
  by_cases hxs : x ∈ s
  · simp only [hind, Set.indicator_of_mem hxs, Pi.zero_apply, smul_eq_zero] at h0
    exact h0.resolve_right hv
  · rw [hmul, Pi.mul_apply, hsx, Set.indicator_of_notMem hxs, mul_zero, Pi.zero_apply]

end LocalFaithfulness

end MeasureTheory.Lp

namespace TauCeti

open MeasureTheory

section ContinuousMap

variable {X 𝕜 E : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ] [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

/-- The **multiplication representation** of `C(X, 𝕜)` on `L²(X, μ; E)`: a continuous function `f`
acts by pointwise multiplication. -/
def continuousMapMultiplication : C(X, 𝕜) →⋆ₐ[𝕜] (Lp E 2 μ →L[𝕜] Lp E 2 μ) where
  toFun f := Lp.multiplicationOperator (ContinuousMap.toLp (E := 𝕜) ∞ μ 𝕜 f)
  map_one' := by
    rw [ContinuousMap.toLp_one, Lp.multiplicationOperator_const, one_smul,
      ContinuousLinearMap.one_def]
  map_mul' f g := by
    rw [ContinuousMap.toLp_mul, ← Lp.multiplicationOperator_comp_multiplicationOperator,
      ContinuousLinearMap.mul_def]
  map_zero' := by simp
  map_add' f g := by simp
  commutes' c := by
    have hc : algebraMap 𝕜 C(X, 𝕜) c = ContinuousMap.const X c := by
      ext x
      simp
    rw [hc, ContinuousMap.toLp_const, Lp.multiplicationOperator_const,
      Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def]
  map_star' f := by
    rw [ContinuousMap.toLp_star, ← Lp.adjoint_multiplicationOperator,
      ContinuousLinearMap.star_eq_adjoint]

/-- The multiplication representation acts by the multiplication operator of the bounded class
of `f`. -/
theorem continuousMapMultiplication_apply (f : C(X, 𝕜)) :
    continuousMapMultiplication (E := E) μ f =
      Lp.multiplicationOperator (ContinuousMap.toLp (E := 𝕜) ∞ μ 𝕜 f) :=
  (rfl)

/-- The multiplication representation acts by pointwise multiplication, almost everywhere. -/
theorem coeFn_continuousMapMultiplication (f : C(X, 𝕜)) (g : Lp E 2 μ) :
    ⇑(continuousMapMultiplication μ f g) =ᵐ[μ] fun x ↦ f x • g x := by
  filter_upwards [Lp.multiplicationOperator_ae (ContinuousMap.toLp (E := 𝕜) ∞ μ 𝕜 f) g,
    ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := 𝕜) μ f] with x h hf
  rw [continuousMapMultiplication_apply, h, hf]

end ContinuousMap

end TauCeti
