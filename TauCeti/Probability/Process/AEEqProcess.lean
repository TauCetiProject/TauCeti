/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Germ.Basic
public import TauCeti.Probability.Process.AEStronglyAdapted

/-!
# Processes up to indistinguishability

For a filtration `𝓕` on `Ω` indexed by `ι` and a measure `P`, this file defines the space
`Ω →ₚ[P, 𝓕] E` of a.e. strongly adapted processes with values in `E`, where two processes are
identified when they are indistinguishable: almost surely, they agree at all times. It is the
process analogue of Mathlib's `MeasureTheory.AEEqFun` (notation `Ω →ₘ[P] E`).

The identification is finer than almost sure equality at each time: on an uncountable index, two
modifications of each other may have different classes. A path property such as having càdlàg paths
is a property of representatives, and a class has it when one of its representatives does.

This is the ambient vector space for spaces of martingales, such as the square-integrable
martingales normed by their terminal value: a norm separates points only once indistinguishable
processes are identified.

The algebraic operations act on representatives. When addition is continuous on `E`, they make
`Ω →ₚ[P, 𝓕] E` a module over any scalars acting continuously on `E`, in the sense that
multiplication by each fixed scalar is continuous (`ContinuousConstSMul`).

## Main definitions

* `TauCeti.AEEqProcess Ω E 𝓕 P`, with notation `Ω →ₚ[P, 𝓕] E`: the quotient of the a.e. strongly
  adapted processes by indistinguishability.
* `TauCeti.AEEqProcess.mk`: the class of an a.e. strongly adapted process.
* `TauCeti.AEEqProcess.lift`: the map on classes given by a function of processes that is invariant
  under indistinguishability.
* `TauCeti.AEEqProcess.cast`: a strongly adapted representative, constant when the class contains a
  constant process; it is a coercion to processes.
* `TauCeti.AEEqProcess.comp`, `TauCeti.AEEqProcess.comp₂`: images by continuous maps of one and two
  variables.
* `TauCeti.AEEqProcess.toGerm`: the germ along `ae P` of the map sending `ω` to its path.
* `TauCeti.AEEqProcess.instModule`: the module structure.

## Main statements

* `TauCeti.AEEqProcess.mk_eq_mk`: two classes are equal iff the processes are indistinguishable.
* `TauCeti.AEEqProcess.mk_coeFn`, `TauCeti.AEEqProcess.coeFn_mk`: the representative of a class
  has that class, and the representative of the class of `X` is indistinguishable from `X`.
* `TauCeti.AEEqProcess.ext_iff_forall_ae_eq`: on a countable index, classes are determined by the
  a.e. classes of the values at each time.
* `TauCeti.AEEqProcess.coeFn_add`, `coeFn_smul`, …: the operations agree with the pointwise ones
  up to indistinguishability.

## Provenance

The definitions of `AEEqProcess`, `mk` and `cast` are those of brownian-motion
(https://github.com/RemyDegenne/brownian-motion, commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0), file `BrownianMotion/Auxiliary/AEEq.lean`,
by Etienne Marion. The statements and proofs were written for this file; they follow Mathlib's
`Mathlib/MeasureTheory/Function/AEEqFun.lean`, by Johannes Hölzl and Zhouhang Zhou.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TauCeti

section Defs

variable {ι Ω : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω}

/-- Indistinguishability, as an equivalence relation on a.e. strongly adapted processes. -/
@[instance_reducible]
private def indistSetoid (E : Type*) [TopologicalSpace E] (𝓕 : Filtration ι mΩ) (P : Measure Ω) :
    Setoid { X : ι → Ω → E // AEStronglyAdapted X 𝓕 P } :=
  ⟨fun X Y ↦ X.val ≡ᵐ[P] Y.val, fun _ ↦ .rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- The space of a.e. strongly adapted processes up to indistinguishability. -/
def AEEqProcess (Ω : Type*) {mΩ : MeasurableSpace Ω} (E : Type*) [TopologicalSpace E]
    (𝓕 : Filtration ι mΩ) (P : Measure Ω) : Type _ :=
  Quotient (indistSetoid E 𝓕 P)

@[inherit_doc]
scoped notation:25 Ω " →ₚ[" P ", " 𝓕 "] " E => AEEqProcess Ω E 𝓕 P

end Defs

namespace AEEqProcess

variable {ι Ω E F G : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}
  {P : Measure Ω} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]

/-- The class of an a.e. strongly adapted process up to indistinguishability. -/
def mk (X : ι → Ω → E) (hX : AEStronglyAdapted X 𝓕 P) : Ω →ₚ[P, 𝓕] E :=
  Quotient.mk'' ⟨X, hX⟩

/-- Two a.e. strongly adapted processes have the same class iff they are indistinguishable. -/
@[simp]
theorem mk_eq_mk {X Y : ι → Ω → E} {hX : AEStronglyAdapted X 𝓕 P}
    {hY : AEStronglyAdapted Y 𝓕 P} : mk X hX = mk Y hY ↔ X ≡ᵐ[P] Y :=
  Quotient.eq''

/-- A property that holds for `mk X hX`, for every a.e. strongly adapted process `X`, holds for
every class of processes. -/
@[elab_as_elim]
theorem induction_on (X : Ω →ₚ[P, 𝓕] E) {p : (Ω →ₚ[P, 𝓕] E) → Prop}
    (H : ∀ X hX, p (mk X hX)) : p X :=
  Quotient.inductionOn X <| Subtype.forall.2 H

/-- The map on classes given by a function `f` of a.e. strongly adapted processes that takes the
same value on indistinguishable processes. -/
def lift {β : Sort*} (f : ∀ X : ι → Ω → E, AEStronglyAdapted X 𝓕 P → β)
    (hf : ∀ X Y hX hY, X ≡ᵐ[P] Y → f X hX = f Y hY) (X : Ω →ₚ[P, 𝓕] E) : β :=
  Quotient.liftOn X (fun Z ↦ f Z.val Z.property) fun Z T h ↦ hf _ _ Z.property T.property h

@[simp]
theorem lift_mk {β : Sort*} (f : ∀ X : ι → Ω → E, AEStronglyAdapted X 𝓕 P → β)
    (hf : ∀ X Y hX hY, X ≡ᵐ[P] Y → f X hX = f Y hY) (X : ι → Ω → E)
    (hX : AEStronglyAdapted X 𝓕 P) : lift f hf (mk X hX) = f X hX := (rfl)

variable (𝓕 P) in
/-- The class of a process that is constant in time and in `ω`. -/
def const (c : E) : Ω →ₚ[P, 𝓕] E :=
  mk (fun _ _ ↦ c) (aestronglyAdapted_const c)

theorem const_def (c : E) : const 𝓕 P c = mk (fun _ _ ↦ c) (aestronglyAdapted_const c) := (rfl)

/-! ### Representatives -/

open scoped Classical in
/-- A strongly adapted representative of a class of processes. If the class contains a process
that is constant in time and in `ω`, the representative is such a constant process. -/
@[coe]
def cast (X : Ω →ₚ[P, 𝓕] E) : ι → Ω → E :=
  if h : ∃ c : E, X = const 𝓕 P c then fun _ _ ↦ h.choose else (Quotient.out X).property.mk _

/-- A strongly adapted representative of a class of processes. -/
instance instCoeFun : CoeFun (Ω →ₚ[P, 𝓕] E) fun _ ↦ ι → Ω → E := ⟨cast⟩

/-- The representative of a class of processes is strongly adapted. -/
protected theorem stronglyAdapted (X : Ω →ₚ[P, 𝓕] E) : StronglyAdapted 𝓕 X := by
  rw [cast]
  split_ifs with h
  · exact stronglyAdapted_const 𝓕 _
  · exact AEStronglyAdapted.stronglyAdapted_mk _

protected theorem aestronglyAdapted (X : Ω →ₚ[P, 𝓕] E) : AEStronglyAdapted X 𝓕 P :=
  X.stronglyAdapted.aestronglyAdapted

/-- The class of the representative of `X` is `X`. -/
@[simp]
theorem mk_coeFn (X : Ω →ₚ[P, 𝓕] E) : mk X X.aestronglyAdapted = X := by
  by_cases h : ∃ c : E, X = const 𝓕 P c
  · simp only [cast, dite_eq_left h]
    exact h.choose_spec.symm
  · simp only [cast, dite_eq_right h]
    conv_rhs => rw [← Quotient.out_eq' X]
    exact mk_eq_mk.2 (Quotient.out X).property.indist_mk.symm

/-- The representative of the class of `X` is indistinguishable from `X`. -/
theorem coeFn_mk (X : ι → Ω → E) (hX : AEStronglyAdapted X 𝓕 P) : mk X hX ≡ᵐ[P] X :=
  mk_eq_mk.1 (mk_coeFn (mk X hX))

/-- Two classes with indistinguishable representatives are equal. -/
@[ext]
theorem ext {X Y : Ω →ₚ[P, 𝓕] E} (h : X ≡ᵐ[P] Y) : X = Y := by
  rwa [← X.mk_coeFn, ← Y.mk_coeFn, mk_eq_mk]

/-- On a countable index, two classes are equal iff their values at each time are a.e. equal. -/
theorem ext_iff_forall_ae_eq [Countable ι] {X Y : Ω →ₚ[P, 𝓕] E} :
    X = Y ↔ ∀ t, X t =ᵐ[P] Y t :=
  AEEqProcess.ext_iff.trans ae_all_iff

/-- The representative of the class of the constant process `c` is indistinguishable from it. -/
theorem coeFn_const (c : E) : const 𝓕 P c ≡ᵐ[P] fun _ _ ↦ c :=
  coeFn_mk _ _

/-- The representative of the class of a constant process is a constant process, for every `ω`. -/
theorem coeFn_const_eq' (c : E) : ∃ c' : E, ⇑(const 𝓕 P c) = fun _ _ ↦ c' := by
  have h : ∃ c' : E, const 𝓕 P c = const 𝓕 P c' := ⟨c, rfl⟩
  exact ⟨h.choose, by rw [cast, dite_eq_left h]⟩

/-- If the measure is nonzero, the representative of the class of the constant process `c` is
equal to `c`, for every time and every `ω`. -/
@[simp]
theorem coeFn_const_eq [NeZero P] (c : E) (t : ι) (ω : Ω) : const 𝓕 P c t ω = c := by
  obtain ⟨c', hc'⟩ := coeFn_const_eq' (𝓕 := 𝓕) (P := P) c
  obtain ⟨_, h⟩ := (coeFn_const (𝓕 := 𝓕) (P := P) c).exists
  simpa only [hc'] using h t

instance instInhabited [Inhabited E] : Inhabited (Ω →ₚ[P, 𝓕] E) := ⟨const 𝓕 P default⟩

/-! ### Images by continuous maps -/

/-- The class of `(t, ω) ↦ g (X t ω)` for a continuous map `g`. -/
def comp (g : E → F) (hg : Continuous g) (X : Ω →ₚ[P, 𝓕] E) : Ω →ₚ[P, 𝓕] F :=
  X.lift (fun Z hZ ↦ mk (fun t ω ↦ g (Z t ω)) (hg.comp_aestronglyAdapted hZ))
    fun _ _ _ _ h ↦ mk_eq_mk.2 (h.fun_comp g)

@[simp]
theorem comp_mk (g : E → F) (hg : Continuous g) (X : ι → Ω → E) (hX : AEStronglyAdapted X 𝓕 P) :
    comp g hg (mk X hX) = mk (fun t ω ↦ g (X t ω)) (hg.comp_aestronglyAdapted hX) := (rfl)

/-- The representative of `comp g hg X` is indistinguishable from the image by `g` of the
representative of `X`. -/
theorem coeFn_comp (g : E → F) (hg : Continuous g) (X : Ω →ₚ[P, 𝓕] E) :
    comp g hg X ≡ᵐ[P] fun t ω ↦ g (X t ω) := by
  conv_lhs => rw [← X.mk_coeFn, comp_mk]
  exact coeFn_mk _ _

/-- The class of `(t, ω) ↦ g (X t ω) (Y t ω)` for a continuous map `g` of two variables. -/
def comp₂ (g : E → F → G) (hg : Continuous (Function.uncurry g)) (X : Ω →ₚ[P, 𝓕] E)
    (Y : Ω →ₚ[P, 𝓕] F) : Ω →ₚ[P, 𝓕] G :=
  Quotient.liftOn₂ X Y
    (fun Z T ↦ mk (fun t ω ↦ g (Z.val t ω) (T.val t ω))
      (hg.comp_aestronglyAdapted₂ Z.property T.property))
    fun _ _ _ _ h h' ↦ mk_eq_mk.2 (Indistinguishable.fun_comp₂ h h' g)

@[simp]
theorem comp₂_mk_mk (g : E → F → G) (hg : Continuous (Function.uncurry g)) (X : ι → Ω → E)
    (Y : ι → Ω → F) (hX : AEStronglyAdapted X 𝓕 P) (hY : AEStronglyAdapted Y 𝓕 P) :
    comp₂ g hg (mk X hX) (mk Y hY) =
      mk (fun t ω ↦ g (X t ω) (Y t ω)) (hg.comp_aestronglyAdapted₂ hX hY) := (rfl)

/-- The representative of `comp₂ g hg X Y` is indistinguishable from the image by `g` of the
representatives of `X` and `Y`. -/
theorem coeFn_comp₂ (g : E → F → G) (hg : Continuous (Function.uncurry g)) (X : Ω →ₚ[P, 𝓕] E)
    (Y : Ω →ₚ[P, 𝓕] F) : comp₂ g hg X Y ≡ᵐ[P] fun t ω ↦ g (X t ω) (Y t ω) := by
  conv_lhs => rw [← X.mk_coeFn, ← Y.mk_coeFn, comp₂_mk_mk]
  exact coeFn_mk _ _

/-! ### The germ of the path map -/

/-- The germ along `ae P` of the map sending `ω` to the path `t ↦ X t ω`. -/
def toGerm (X : Ω →ₚ[P, 𝓕] E) : Germ (ae P) (ι → E) :=
  X.lift (fun Z _ ↦ ((fun ω t ↦ Z t ω : Ω → ι → E) : Germ (ae P) (ι → E)))
    fun _ _ _ _ h ↦ Germ.coe_eq.2 h.ae_eq

@[simp]
theorem mk_toGerm (X : ι → Ω → E) (hX : AEStronglyAdapted X 𝓕 P) :
    (mk X hX).toGerm = ((fun ω t ↦ X t ω : Ω → ι → E) : Germ (ae P) (ι → E)) := (rfl)

/-- The germ of `X` is the germ of the path map of its representative. -/
theorem toGerm_eq (X : Ω →ₚ[P, 𝓕] E) :
    X.toGerm = ((fun ω t ↦ X t ω : Ω → ι → E) : Germ (ae P) (ι → E)) := by
  rw [← mk_toGerm X X.aestronglyAdapted, mk_coeFn]

/-- A class of processes is determined by the germ of its path map. -/
theorem toGerm_injective :
    Function.Injective (toGerm : (Ω →ₚ[P, 𝓕] E) → Germ (ae P) (ι → E)) := fun X Y h ↦
  ext <| EventuallyEq.indist <| Germ.coe_eq.1 <| by rwa [← toGerm_eq, ← toGerm_eq]

/-- The germ of the image of `X` by a continuous map `g` is the image of the germ of `X` by the
composition of paths with `g`. -/
@[simp]
theorem comp_toGerm (g : E → F) (hg : Continuous g) (X : Ω →ₚ[P, 𝓕] E) :
    (comp g hg X).toGerm = X.toGerm.map (fun p t ↦ g (p t)) :=
  induction_on X fun _ _ ↦ (rfl)

/-- The germ of the image of `X` and `Y` by a continuous map `g` of two variables is the image of
their germs by the pointwise application of `g` to two paths. -/
@[simp]
theorem comp₂_toGerm (g : E → F → G) (hg : Continuous (Function.uncurry g)) (X : Ω →ₚ[P, 𝓕] E)
    (Y : Ω →ₚ[P, 𝓕] F) :
    (comp₂ g hg X Y).toGerm = X.toGerm.map₂ (fun p q t ↦ g (p t) (q t)) Y.toGerm :=
  induction_on X fun _ _ ↦ induction_on Y fun _ _ ↦ (rfl)

/-! ### Algebraic structure -/

section Zero

variable [Zero E]

instance instZero : Zero (Ω →ₚ[P, 𝓕] E) := ⟨const 𝓕 P 0⟩

theorem zero_def :
    (0 : Ω →ₚ[P, 𝓕] E) = mk 0 (stronglyAdapted_zero E 𝓕).aestronglyAdapted := (rfl)

/-- The representative of `0` is indistinguishable from the process `0`. -/
theorem coeFn_zero : ⇑(0 : Ω →ₚ[P, 𝓕] E) ≡ᵐ[P] 0 := coeFn_const 0

/-- If the measure is nonzero, the representative of `0` is the process `0`. -/
@[simp]
theorem coeFn_zero_eq [NeZero P] : ⇑(0 : Ω →ₚ[P, 𝓕] E) = 0 :=
  funext₂ (coeFn_const_eq 0)

@[simp]
theorem zero_toGerm : (0 : Ω →ₚ[P, 𝓕] E).toGerm = 0 := (rfl)

/-- The class of a process is `0` iff almost surely the process vanishes at all times. -/
@[simp]
theorem mk_eq_zero {X : ι → Ω → E} {hX : AEStronglyAdapted X 𝓕 P} :
    mk X hX = 0 ↔ X ≡ᵐ[P] 0 := by
  rw [zero_def, mk_eq_mk]

end Zero

section Add

variable [Add E] [ContinuousAdd E]

instance instAdd : Add (Ω →ₚ[P, 𝓕] E) := ⟨comp₂ (· + ·) continuous_add⟩

@[simp]
theorem mk_add_mk (X Y : ι → Ω → E) (hX : AEStronglyAdapted X 𝓕 P)
    (hY : AEStronglyAdapted Y 𝓕 P) : mk X hX + mk Y hY = mk (X + Y) (hX.add hY) := (rfl)

/-- The representative of `X + Y` is indistinguishable from the sum of the representatives. -/
theorem coeFn_add (X Y : Ω →ₚ[P, 𝓕] E) : ⇑(X + Y) ≡ᵐ[P] ⇑X + ⇑Y := coeFn_comp₂ _ _ X Y

@[simp]
theorem add_toGerm (X Y : Ω →ₚ[P, 𝓕] E) : (X + Y).toGerm = X.toGerm + Y.toGerm :=
  comp₂_toGerm _ _ X Y

end Add

section Neg

variable [Neg E] [ContinuousNeg E]

instance instNeg : Neg (Ω →ₚ[P, 𝓕] E) := ⟨comp Neg.neg continuous_neg⟩

@[simp]
theorem neg_mk (X : ι → Ω → E) (hX : AEStronglyAdapted X 𝓕 P) :
    -mk X hX = mk (-X) hX.neg := (rfl)

/-- The representative of `-X` is indistinguishable from the negation of the representative. -/
theorem coeFn_neg (X : Ω →ₚ[P, 𝓕] E) : ⇑(-X) ≡ᵐ[P] -⇑X := coeFn_comp _ _ X

@[simp]
theorem neg_toGerm (X : Ω →ₚ[P, 𝓕] E) : (-X).toGerm = -X.toGerm :=
  comp_toGerm _ _ X

end Neg

section Sub

variable [Sub E] [ContinuousSub E]

instance instSub : Sub (Ω →ₚ[P, 𝓕] E) := ⟨comp₂ (· - ·) continuous_sub⟩

@[simp]
theorem mk_sub_mk (X Y : ι → Ω → E) (hX : AEStronglyAdapted X 𝓕 P)
    (hY : AEStronglyAdapted Y 𝓕 P) : mk X hX - mk Y hY = mk (X - Y) (hX.sub hY) := (rfl)

/-- The representative of `X - Y` is indistinguishable from the difference of the
representatives. -/
theorem coeFn_sub (X Y : Ω →ₚ[P, 𝓕] E) : ⇑(X - Y) ≡ᵐ[P] ⇑X - ⇑Y := coeFn_comp₂ _ _ X Y

@[simp]
theorem sub_toGerm (X Y : Ω →ₚ[P, 𝓕] E) : (X - Y).toGerm = X.toGerm - Y.toGerm :=
  comp₂_toGerm _ _ X Y

end Sub

section SMul

variable {𝕜 : Type*} [SMul 𝕜 E] [ContinuousConstSMul 𝕜 E]

instance instSMul : SMul 𝕜 (Ω →ₚ[P, 𝓕] E) :=
  ⟨fun c ↦ comp (c • ·) (continuous_const_smul c)⟩

@[simp]
theorem smul_mk (c : 𝕜) (X : ι → Ω → E) (hX : AEStronglyAdapted X 𝓕 P) :
    c • mk X hX = mk (c • X) (hX.const_smul c) := (rfl)

/-- The representative of `c • X` is indistinguishable from `c` times the representative of `X`. -/
theorem coeFn_smul (c : 𝕜) (X : Ω →ₚ[P, 𝓕] E) : ⇑(c • X) ≡ᵐ[P] c • ⇑X := coeFn_comp _ _ X

@[simp]
theorem smul_toGerm (c : 𝕜) (X : Ω →ₚ[P, 𝓕] E) : (c • X).toGerm = c • X.toGerm :=
  comp_toGerm _ _ X

end SMul

instance instAddCommMonoid [AddCommMonoid E] [ContinuousAdd E] :
    AddCommMonoid (Ω →ₚ[P, 𝓕] E) :=
  toGerm_injective.addCommMonoid toGerm zero_toGerm add_toGerm fun X n ↦ smul_toGerm n X

instance instAddCommGroup [AddCommGroup E] [IsTopologicalAddGroup E] :
    AddCommGroup (Ω →ₚ[P, 𝓕] E) :=
  toGerm_injective.addCommGroup toGerm zero_toGerm add_toGerm neg_toGerm sub_toGerm
    (fun X n ↦ smul_toGerm n X) fun X n ↦ smul_toGerm n X

/-- If addition is continuous on `E`, the processes up to indistinguishability form a module over
any semiring `𝕜` acting on `E` such that multiplication by each fixed scalar is continuous. -/
instance instModule {𝕜 : Type*} [Semiring 𝕜] [AddCommMonoid E] [ContinuousAdd E] [Module 𝕜 E]
    [ContinuousConstSMul 𝕜 E] : Module 𝕜 (Ω →ₚ[P, 𝓕] E) :=
  toGerm_injective.module 𝕜 ⟨⟨toGerm, zero_toGerm⟩, add_toGerm⟩ smul_toGerm

end AEEqProcess

end TauCeti
