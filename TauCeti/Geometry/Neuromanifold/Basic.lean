/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Setoid.Basic

/-!
# Realized functions and parameter fibres

A supplied realization map `f : W → X → Y` describes a fixed parametric model without
prescribing an architecture representation. Its neuromanifold `realizedFunctions f` is the
set of functions realized by its parameters; `parametrization f` corestricts the realization
map to this set. Equality here means equality at every input, with no topology, regularity,
or manifold structure assumed.

The fibres and the kernel setoid describe parameter redundancy. Their quotient is equivalent
to the realized-function type, and maps constant on fibres factor uniquely through the
parametrization. For reparametrization and restriction of parameters, see
`TauCeti.Geometry.Neuromanifold.Reparametrization`. For postcomposition on outputs and
precomposition on inputs, see `TauCeti.Geometry.Neuromanifold.Transport`.
A fibre is nonempty exactly over a realized function; an empty parameter type realizes no
function, and a subsingleton parameter type realizes at most one function (with any parameter
realizing the sole function and having all of `W` as its fibre).

Given an equivalence relation `s` on parameters, such as the symmetries of an architecture, a
parameter `w` is identifiable modulo `s` (`IdentifiableAt`) when its whole realization fibre is
its `s`-class. Every parameter is identifiable modulo `s` exactly when `s = parameterSetoid f`;
when the `s`-classes lie in realization fibres, identifiability at `w` is injectivity at the
class of `w` of the parametrization induced on `Quotient s`.

A presentation of `f` is a coefficient map `c : W → V` with an evaluation `E : V → X → Y`
satisfying `E (c w) = f w`. The realized functions are always the evaluations of the
coefficient image. Parameter equivalence coincides with coefficient equality exactly when `E`
is injective on the coefficient image (`Set.InjOn E (Set.range c)`), in which case evaluation
identifies the coefficient image with the realized-function type. When `E` is globally
injective (faithful), realization fibres over evaluations `E v` are coefficient preimages
`c ⁻¹' {v}` even for `v` outside the coefficient image. None of these results requires
linearity of `E`.

The definitions follow Marchetti–Shahverdi–Mereta–Trager–Kohn,
*Algebra Unveils Deep Learning — An Invitation to Neuroalgebraic Geometry*,
[arXiv:2501.18915v2](https://arxiv.org/abs/2501.18915v2), Definition 3.1 and §4.3.
The elementary comparison and factorization results below are consequences of these
definitions, rather than additional results attributed to that paper. The constructions use
Mathlib's `Set.rangeFactorization`, `Setoid.ker`, and `Setoid.quotientKerEquivRange`.
-/

public section

namespace TauCeti.Neuromanifold

variable {W X Y : Type*}

/-! ### Realized functions and parametrization -/

/-- The neuromanifold of a supplied realization map: its set of realized functions. -/
def realizedFunctions (f : W → X → Y) : Set (X → Y) := Set.range f

/-- The realized functions form the ordinary range of the supplied realization map. -/
theorem realizedFunctions_def (f : W → X → Y) : realizedFunctions f = Set.range f := (rfl)

/-- A function is realized exactly when it has a parameter witness. -/
@[simp] theorem mem_realizedFunctions (f : W → X → Y) (g : X → Y) :
    g ∈ realizedFunctions f ↔ ∃ w, f w = g := Iff.rfl

/-- Some function is realized exactly when there is a parameter. -/
@[simp] theorem realizedFunctions_nonempty_iff (f : W → X → Y) :
    (realizedFunctions f).Nonempty ↔ Nonempty W :=
  Set.range_nonempty_iff_nonempty

/-- No function is realized exactly when there are no parameters. -/
@[simp] theorem realizedFunctions_eq_empty_iff (f : W → X → Y) :
    realizedFunctions f = ∅ ↔ IsEmpty W :=
  Set.range_eq_empty_iff

/-- With no parameters the neuromanifold is empty. -/
@[simp] theorem realizedFunctions_of_isEmpty [IsEmpty W] (f : W → X → Y) :
    realizedFunctions f = ∅ :=
  Set.range_eq_empty f

/-- In a subsingleton parameter type, any parameter realizes the sole function in the
neuromanifold. -/
theorem realizedFunctions_eq_singleton [Subsingleton W] (f : W → X → Y) (w : W) :
    realizedFunctions f = {f w} := by
  have : Nonempty W := ⟨w⟩
  rw [realizedFunctions_def]
  exact Set.range_eq_singleton fun v => congrArg f (Subsingleton.elim v w)

/-- With a single parameter the neuromanifold consists of the one function it realizes. -/
theorem realizedFunctions_unique [Unique W] (f : W → X → Y) :
    realizedFunctions f = {f default} :=
  realizedFunctions_eq_singleton f default

/-- The realization map with codomain restricted to its neuromanifold. -/
def parametrization (f : W → X → Y) : W → realizedFunctions f :=
  Set.rangeFactorization f

/-- Forgetting membership in the neuromanifold recovers the supplied realization map. -/
@[simp] theorem parametrization_coe (f : W → X → Y) (w : W) :
    (parametrization f w : X → Y) = f w := (rfl)

/-- Every realized function is represented by a parameter. -/
@[simp] theorem parametrization_surjective (f : W → X → Y) :
    Function.Surjective (parametrization f) := Set.rangeFactorization_surjective

/-- Two parameters have the same image under the parametrization exactly when they realize
the same function. -/
@[simp] theorem parametrization_eq_iff (f : W → X → Y) (w v : W) :
    parametrization f w = parametrization f v ↔ f w = f v :=
  Set.rangeFactorization_eq_rangeFactorization_iff w v

/-- The parametrization is injective exactly when the realization map is injective. -/
@[simp] theorem parametrization_injective_iff (f : W → X → Y) :
    Function.Injective (parametrization f) ↔ Function.Injective f :=
  Set.rangeFactorization_injective

/-! ### Realization fibres and parameter equivalence -/

/-- The parameters that realize a specified ambient function. -/
def fiber (f : W → X → Y) (g : X → Y) : Set W := f ⁻¹' {g}

/-- A realization fibre is the singleton preimage, exposing the ordinary set preimage API. -/
theorem fiber_def (f : W → X → Y) (g : X → Y) : fiber f g = f ⁻¹' {g} := (rfl)

/-- Membership in a realization fibre is equality of the whole realized function. -/
@[simp] theorem mem_fiber (f : W → X → Y) (g : X → Y) (w : W) :
    w ∈ fiber f g ↔ f w = g := Iff.rfl

/-- Distinct ambient functions have disjoint parameter fibres. -/
theorem disjoint_fiber (f : W → X → Y) {g h : X → Y} (hne : g ≠ h) :
    Disjoint (fiber f g) (fiber f h) :=
  (Set.disjoint_singleton.mpr hne).preimage f

/-- A realization fibre is nonempty exactly over a realized function. -/
@[simp] theorem fiber_nonempty_iff (f : W → X → Y) (g : X → Y) :
    (fiber f g).Nonempty ↔ g ∈ realizedFunctions f :=
  Set.preimage_singleton_nonempty

/-- A realization fibre is empty exactly over a function that is not realized. -/
@[simp] theorem fiber_eq_empty_iff (f : W → X → Y) (g : X → Y) :
    fiber f g = ∅ ↔ g ∉ realizedFunctions f :=
  Set.preimage_singleton_eq_empty

/-- All parameters of a subsingleton parameter type realize the same function. -/
theorem fiber_eq_univ [Subsingleton W] (f : W → X → Y) (w : W) :
    fiber f (f w) = Set.univ := by
  ext v
  simp [Subsingleton.elim v w]

/-- Two parameters are equivalent when they realize the same function. -/
def parameterSetoid (f : W → X → Y) : Setoid W := Setoid.ker f

/-- Parameter equivalence is the kernel setoid of the realization map. -/
theorem parameterSetoid_def (f : W → X → Y) : parameterSetoid f = Setoid.ker f := (rfl)

/-- Parameter equivalence is equality of realized functions. -/
@[simp] theorem parameterSetoid_iff (f : W → X → Y) (w v : W) :
    parameterSetoid f w v ↔ f w = f v := Iff.rfl

/-- The fibre over a realized function is the equivalence class of its parameter. -/
theorem fiber_eq_class (f : W → X → Y) (w : W) :
    fiber f (f w) = {v | parameterSetoid f v w} := (rfl)

/-! ### Quotient and factorization -/

/-- Parameters modulo realization equality are equivalent to realized functions.
This is a set equivalence and makes no assertion about quotient topologies. -/
noncomputable def quotientEquiv (f : W → X → Y) :
    Quotient (parameterSetoid f) ≃ realizedFunctions f := Setoid.quotientKerEquivRange f

/-- The quotient comparison sends a parameter class to its realized function. -/
@[simp] theorem quotientEquiv_mk (f : W → X → Y) (w : W) :
    quotientEquiv f (Quotient.mk (parameterSetoid f) w) = parametrization f w :=
  Subtype.ext rfl

/-- The inverse quotient comparison recovers the class of a realizing parameter. -/
@[simp] theorem quotientEquiv_symm_parametrization (f : W → X → Y) (w : W) :
    (quotientEquiv f).symm (parametrization f w) = Quotient.mk (parameterSetoid f) w := by
  apply (quotientEquiv f).injective
  simp

/-- A map factors uniquely through realized functions exactly when it is constant on
each realization fibre. No inhabitedness of the parameter or target type is needed. -/
theorem existsUnique_factor_iff {Z : Sort*} (f : W → X → Y) (h : W → Z) :
    (∃! k : realizedFunctions f → Z, k ∘ parametrization f = h) ↔
      h.FactorsThrough f := by
  constructor
  · rintro ⟨k, rfl, -⟩ w v hwv
    exact congrArg k ((parametrization_eq_iff f w v).mpr hwv)
  · intro hh
    have hk₀ : (h ∘ Set.rangeSplitting f) ∘ parametrization f = h :=
      funext fun w => hh ((Set.apply_rangeSplitting f (parametrization f w)).trans
        (parametrization_coe f w))
    exact ⟨h ∘ Set.rangeSplitting f, hk₀, fun k hk =>
      (parametrization_surjective f).injective_comp_right (hk.trans hk₀.symm)⟩

/-! ### Identifiability modulo a symmetry -/

/-- A parameter `w` is identifiable modulo an equivalence relation `s` on parameters when its
whole realization fibre is exactly its `s`-class. -/
def IdentifiableAt (f : W → X → Y) (s : Setoid W) (w : W) : Prop :=
  fiber f (f w) = {v | s v w}

/-- Identifiability at `w` says that a parameter realizes the same function as `w` exactly when
it is `s`-equivalent to `w`. -/
theorem identifiableAt_iff {f : W → X → Y} {s : Setoid W} {w : W} :
    IdentifiableAt f s w ↔ ∀ v, f v = f w ↔ s v w :=
  Set.ext_iff

/-- Every parameter is identifiable modulo realization equality itself. -/
theorem identifiableAt_parameterSetoid (f : W → X → Y) (w : W) :
    IdentifiableAt f (parameterSetoid f) w :=
  fiber_eq_class f w

/-- Every parameter is identifiable modulo `s` exactly when `s` is parameter equivalence. -/
theorem forall_identifiableAt_iff_eq (f : W → X → Y) (s : Setoid W) :
    (∀ w, IdentifiableAt f s w) ↔ s = parameterSetoid f := by
  simp only [identifiableAt_iff, Setoid.ext_iff, parameterSetoid_iff]
  exact ⟨fun h v w => (h w v).symm, fun h w v => (h v w).symm⟩

/-- The parametrization induced on the quotient by an equivalence relation whose classes lie
in realization fibres. -/
def quotientParametrization (f : W → X → Y) {s : Setoid W} (h : s ≤ parameterSetoid f) :
    Quotient s → realizedFunctions f :=
  Quotient.lift (parametrization f) fun _ _ hvw => Subtype.ext (h hvw)

/-- The induced parametrization sends a class to the function realized by a representative. -/
@[simp] theorem quotientParametrization_mk (f : W → X → Y) {s : Setoid W}
    (h : s ≤ parameterSetoid f) (w : W) :
    quotientParametrization f h (Quotient.mk s w) = parametrization f w := (rfl)

/-- The induced parametrization is surjective. -/
@[simp] theorem quotientParametrization_surjective (f : W → X → Y) {s : Setoid W}
    (h : s ≤ parameterSetoid f) : Function.Surjective (quotientParametrization f h) := by
  intro g
  obtain ⟨w, rfl⟩ := parametrization_surjective f g
  exact ⟨Quotient.mk s w, quotientParametrization_mk f h w⟩

/-- When the classes of `s` lie in realization fibres, identifiability at `w` only asks that
the fibre through `w` be contained in the class of `w`. -/
theorem identifiableAt_iff_fiber_subset {f : W → X → Y} {s : Setoid W}
    (h : s ≤ parameterSetoid f) {w : W} :
    IdentifiableAt f s w ↔ fiber f (f w) ⊆ {v | s v w} :=
  ⟨Eq.subset, fun hsub => hsub.antisymm fun _ hv => h hv⟩

/-- Identifiability at `w` is injectivity of the induced parametrization at the class
of `w`. -/
theorem identifiableAt_iff_quotientParametrization {f : W → X → Y} {s : Setoid W}
    (h : s ≤ parameterSetoid f) {w : W} :
    IdentifiableAt f s w ↔ ∀ q : Quotient s,
      quotientParametrization f h q = quotientParametrization f h (Quotient.mk s w) →
        q = Quotient.mk s w := by
  rw [identifiableAt_iff_fiber_subset h]
  refine ⟨fun hsub q hq => ?_, fun hinj v hv => ?_⟩
  · induction q using Quotient.inductionOn with
    | h v => exact Quotient.sound (hsub (congrArg Subtype.val hq))
  · exact Quotient.exact (hinj (Quotient.mk s v) (Subtype.ext hv))

/-- Every parameter is identifiable modulo `s` exactly when the induced parametrization is
injective. -/
theorem forall_identifiableAt_iff_injective {f : W → X → Y} {s : Setoid W}
    (h : s ≤ parameterSetoid f) :
    (∀ w, IdentifiableAt f s w) ↔ Function.Injective (quotientParametrization f h) := by
  have hker : Setoid.ker (parametrization f) = parameterSetoid f := by
    ext w v
    simp
  rw [forall_identifiableAt_iff_eq, eq_comm, ← hker]
  -- Expose the quotient lift to apply Mathlib's criterion for its injectivity.
  unfold quotientParametrization
  exact (Setoid.lift_injective_iff_ker_eq_of_le (h.trans hker.ge)).symm

/-! ### Presentations -/

section Presentations

variable {V : Type*} {f : W → X → Y} {E : V → X → Y} {c : W → V}

/-- The functions realized by `f` are the evaluations of the coefficient image of any
presentation `E (c w) = f w`. -/
theorem realizedFunctions_eq_image_range (h : ∀ w, E (c w) = f w) :
    realizedFunctions f = E '' Set.range c := by
  rw [realizedFunctions_def, ← Set.range_comp]
  exact congrArg Set.range (funext fun w => (h w).symm)

/-- For a presentation `E (c w) = f w`, parameter equivalence coincides with coefficient
equality exactly when `E` is injective on the coefficient image. -/
theorem parameterSetoid_eq_ker_iff (h : ∀ w, E (c w) = f w) :
    parameterSetoid f = Setoid.ker c ↔ Set.InjOn E (Set.range c) := by
  simp only [Setoid.ext_iff, parameterSetoid_iff, Setoid.ker_def, ← h]
  refine ⟨?_, fun hE => ?_⟩
  · rintro hker _ ⟨w, rfl⟩ _ ⟨v, rfl⟩ hE
    exact (hker w v).mp hE
  · intro w v
    exact ⟨fun hf => hE ⟨w, rfl⟩ ⟨v, rfl⟩ hf, congrArg E⟩

/-- For a faithful presentation, the realization fibre over the evaluation of `v` is the set of
parameters with coefficients `v`. -/
theorem fiber_apply_eq_preimage (hE : Function.Injective E) (h : ∀ w, E (c w) = f w) (v : V) :
    fiber f (E v) = c ⁻¹' {v} := by
  ext w
  rw [mem_fiber, Set.mem_preimage, Set.mem_singleton_iff, ← h, hE.eq_iff]

/-- For a presentation whose evaluation is injective on the coefficient image, evaluation
identifies the coefficient image with the realized functions. -/
noncomputable def rangeEquivRealizedFunctions (hE : Set.InjOn E (Set.range c))
    (h : ∀ w, E (c w) = f w) :
    Set.range c ≃ realizedFunctions f :=
  (Equiv.Set.imageOfInjOn E _ hE).trans (Set.equivOfEq (realizedFunctions_eq_image_range h).symm)

/-- The identification of the coefficient image with the realized functions is evaluation. -/
@[simp] theorem coe_rangeEquivRealizedFunctions_apply (hE : Set.InjOn E (Set.range c))
    (h : ∀ w, E (c w) = f w) (z : Set.range c) :
    (rangeEquivRealizedFunctions hE h z : X → Y) = E z := (rfl)

/-- The identification sends the coefficient of a parameter to its realized function. -/
@[simp] theorem rangeEquivRealizedFunctions_rangeFactorization (hE : Set.InjOn E (Set.range c))
    (h : ∀ w, E (c w) = f w) (w : W) :
    rangeEquivRealizedFunctions hE h (Set.rangeFactorization c w) = parametrization f w := by
  apply Subtype.ext
  rw [coe_rangeEquivRealizedFunctions_apply, Set.subtypeVal_rangeFactorization,
    parametrization_coe, h]

/-- The inverse identification sends a parametrized function to its coefficient. -/
@[simp] theorem rangeEquivRealizedFunctions_symm_parametrization (hE : Set.InjOn E (Set.range c))
    (h : ∀ w, E (c w) = f w) (w : W) :
    (rangeEquivRealizedFunctions hE h).symm (parametrization f w) =
      Set.rangeFactorization c w :=
  (rangeEquivRealizedFunctions hE h).symm_apply_eq.mpr
    (rangeEquivRealizedFunctions_rangeFactorization hE h w).symm

/-- Applying `E` to the coefficient assigned by the inverse identification recovers the
original realized function. -/
theorem apply_coe_rangeEquivRealizedFunctions_symm (hE : Set.InjOn E (Set.range c))
    (h : ∀ w, E (c w) = f w) (g : realizedFunctions f) :
    E ((rangeEquivRealizedFunctions hE h).symm g : V) = g := by
  simpa only [coe_rangeEquivRealizedFunctions_apply] using
    congrArg Subtype.val ((rangeEquivRealizedFunctions hE h).apply_symm_apply g)

end Presentations

end TauCeti.Neuromanifold
