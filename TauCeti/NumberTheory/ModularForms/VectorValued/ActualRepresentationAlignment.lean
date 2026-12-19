/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/
module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
public import Mathlib.NumberTheory.ModularForms.Basic
public import Mathlib.RepresentationTheory.Equiv

/-!
# Representations detected by the actual values of a covariant family

A vector-valued modular function need not span its advertised coefficient space.  Consequently,
an identity between two such functions only detects the representations on the subspaces spanned
by their actual values.  This file isolates that linear-algebraic point.

The scalar `factor` models the common weight factor.  It is kept abstract so that the results also
apply to vector-valued modular forms for subgroups and to other normalizations of the slash action.
-/

@[expose] public section

open Set UpperHalfPlane
open scoped Manifold MatrixGroups

namespace TauCeti

variable {K G X V W : Type*}

/-- The standard real general-linear action on the upper half-plane, exposed locally. -/
noncomputable local instance upperHalfPlaneGLAction : MulAction (GL (Fin 2) ℝ) ℍ :=
  UpperHalfPlane.glAction

/-- The upper-half-plane action of the integral special linear group. -/
noncomputable local instance upperHalfPlaneSL2ZAction : MulAction SL(2, ℤ) ℍ :=
  MulAction.compHom ℍ (Matrix.SpecialLinearGroup.mapGL ℝ)

section ObservableSpan

variable [Semiring K] [AddCommMonoid V] [Module K V]

/-- The subspace observable from the actual values of a family. -/
def actualValueSpan (F : X → V) : Submodule K V :=
  Submodule.span K (Set.range F)

lemma mem_actualValueSpan (F : X → V) (x : X) : F x ∈ actualValueSpan (K := K) F :=
  Submodule.subset_span ⟨x, rfl⟩

end ObservableSpan

section CovariantFamily

variable [Semiring K] [Monoid G] [MulAction G X]
  [AddCommMonoid V] [Module K V]

/-- Covariance of an actual family with a common scalar factor. -/
structure IsActualCovariantFamily (rho : Representation K G V) (factor : G → X → K)
    (F : X → V) : Prop where
  covariance (g : G) (x : X) : F (g • x) = factor g x • rho g (F x)

end CovariantFamily

/-- A holomorphic vector-valued modular family with its genuine weight and representation law. -/
structure IsHolomorphicSL2ZCovariantFamily {ι : Type*}
    (rho : Representation ℂ SL(2, ℤ) (ι → ℂ)) (k : ℤ) (F : ℍ → ι → ℂ) : Prop where
  holomorphic (i : ι) : MDiff fun τ ↦ F τ i
  covariance (g : SL(2, ℤ)) (τ : ℍ) :
    F (g • τ) = UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g) (τ : ℂ) ^ k •
      rho g (F τ)

namespace IsHolomorphicSL2ZCovariantFamily

variable {ι : Type*} {rho : Representation ℂ SL(2, ℤ) (ι → ℂ)}
  {k : ℤ} {F : ℍ → ι → ℂ}

/-- Forgetting holomorphy leaves the exact covariant-family hypothesis used by the algebraic
observable-span results. -/
lemma toIsActualCovariantFamily (hF : IsHolomorphicSL2ZCovariantFamily rho k F) :
    IsActualCovariantFamily (X := ℍ) rho
      (fun g (τ : ℍ) ↦
        UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g) (τ : ℂ) ^ k) F where
  covariance := hF.covariance

end IsHolomorphicSL2ZCovariantFamily

namespace IsActualCovariantFamily

section SemiringCore

variable [Semiring K] [Group G] [MulAction G X]
  [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W]

variable {rho : Representation K G V} {sigma : Representation K G W}
  {factor : G → X → K} {F : X → V} {H : X → W}

/-- Applying inverse covariance expresses the representation of an actual value as a scalar
multiple of another actual value. No nonvanishing assumption on the scalar factor is needed. -/
lemma map_value_eq_inverseFactor (hF : IsActualCovariantFamily rho factor F) (g : G) (x : X) :
    rho g (F x) = factor g⁻¹ (g • x) • F (g • x) := by
  simpa only [inv_smul_smul, map_smul, rho.self_inv_apply] using
    congrArg (rho g) (hF.covariance g⁻¹ (g • x))

/-- The span of the actual values is stable under the representation. -/
lemma stable (hF : IsActualCovariantFamily rho factor F) (g : G) :
    actualValueSpan (K := K) F ≤ (actualValueSpan (K := K) F).comap (rho g) := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
      obtain ⟨x, rfl⟩ := hv
      change rho g (F x) ∈ actualValueSpan (K := K) F
      rw [hF.map_value_eq_inverseFactor g x]
      exact (actualValueSpan (K := K) F).smul_mem (factor g⁻¹ (g • x))
        (mem_actualValueSpan F (g • x))
  | zero => simp
  | add u v _ _ hu hv => simpa using add_mem hu hv
  | smul c v _ hv => simpa using (actualValueSpan (K := K) F).smul_mem c hv

/-- The representation on the actual value span. -/
def onActualValueSpan (hF : IsActualCovariantFamily rho factor F) :
    Representation K G (actualValueSpan (K := K) F) :=
  rho.subrepresentation (actualValueSpan (K := K) F) hF.stable

/-- A pointwise linear image has exactly the image of the original actual value span. -/
lemma map_actualValueSpan (P : V →ₗ[K] W) (hPF : ∀ x, H x = P (F x)) :
    (actualValueSpan (K := K) F).map P = actualValueSpan (K := K) H := by
  rw [actualValueSpan, actualValueSpan, Submodule.map_span]
  congr 1
  ext w
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, hPF x⟩
  · rintro ⟨x, rfl⟩
    exact ⟨F x, ⟨x, rfl⟩, (hPF x).symm⟩

/-- Same-weight covariance forces a pointwise comparison map to intertwine on actual values. -/
lemma intertwines_value (hF : IsActualCovariantFamily rho factor F)
    (hH : IsActualCovariantFamily sigma factor H) (P : V →ₗ[K] W)
    (hPF : ∀ x, H x = P (F x)) (g : G) (x : X) :
    P (rho g (F x)) = sigma g (P (F x)) := by
  rw [hF.map_value_eq_inverseFactor g x, map_smul, ← hPF (g • x),
    ← hH.map_value_eq_inverseFactor g x, hPF x]

/-- Same-weight covariance forces a pointwise comparison map to intertwine on the whole
observable value span. -/
lemma intertwines_on_actualValueSpan (hF : IsActualCovariantFamily rho factor F)
    (hH : IsActualCovariantFamily sigma factor H) (P : V →ₗ[K] W)
    (hPF : ∀ x, H x = P (F x)) (g : G) (v : V)
    (hv : v ∈ actualValueSpan (K := K) F) :
    P (rho g v) = sigma g (P v) := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
      obtain ⟨x, rfl⟩ := hv
      exact hF.intertwines_value hH P hPF g x
  | zero => simp
  | add u v _ _ hu hv => simpa using congrArg₂ (· + ·) hu hv
  | smul c v _ hv => simpa using congrArg (c • ·) hv

/-- The comparison restricted to the observable value spans. -/
def actualSpanMap (P : V →ₗ[K] W) (hPF : ∀ x, H x = P (F x)) :
    actualValueSpan (K := K) F →ₗ[K] actualValueSpan (K := K) H :=
  P.domRestrict (actualValueSpan (K := K) F) |>.codRestrict
    (actualValueSpan (K := K) H) <| by
    intro v
    rw [← map_actualValueSpan (K := K) P hPF]
    exact ⟨v, v.property, rfl⟩

/-- The restricted comparison is an intertwining map. -/
def actualSpanIntertwiningMap (hF : IsActualCovariantFamily rho factor F)
    (hH : IsActualCovariantFamily sigma factor H) (P : V →ₗ[K] W)
    (hPF : ∀ x, H x = P (F x)) :
    (hF.onActualValueSpan).IntertwiningMap hH.onActualValueSpan :=
  (actualSpanMap P hPF).intertwiningMap_of_isIntertwiningMap _ _ <| by
    intro g v
    apply Subtype.ext
    exact hF.intertwines_on_actualValueSpan hH P hPF g v v.property

/-- Every actual value of the target has a preimage in the source value span. -/
lemma actualSpanMap_surjective (P : V →ₗ[K] W) (hPF : ∀ x, H x = P (F x)) :
    Function.Surjective (actualSpanMap P hPF) := by
  intro w
  have hw : (w : W) ∈ (actualValueSpan (K := K) F).map P := by
    rw [map_actualValueSpan (K := K) P hPF]
    exact w.property
  obtain ⟨v, hv, hPv⟩ := hw
  exact ⟨⟨v, hv⟩, Subtype.ext hPv⟩

/-- The kernel invisible to the second family is stable under the action. -/
lemma actualSpan_ker_stable (hF : IsActualCovariantFamily rho factor F)
    (hH : IsActualCovariantFamily sigma factor H) (P : V →ₗ[K] W)
    (hPF : ∀ x, H x = P (F x)) (g : G) :
    LinearMap.ker (actualSpanMap P hPF) ≤
      (LinearMap.ker (actualSpanMap P hPF)).comap (hF.onActualValueSpan g) := by
  intro v hv
  rw [Submodule.mem_comap, LinearMap.mem_ker]
  rw [LinearMap.mem_ker] at hv
  apply Subtype.ext
  change P (rho g v) = 0
  rw [hF.intertwines_on_actualValueSpan hH P hPF g v v.property]
  have hv' : P v = 0 := congrArg Subtype.val hv
  simp [hv']

end SemiringCore

section RingQuotient

variable [Ring K] [Group G] [MulAction G X]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

variable {rho : Representation K G V} {sigma : Representation K G W}
  {factor : G → X → K} {F : X → V} {H : X → W}

/-- The quotient of the source value-span representation by the invisible kernel is equivalent to
the target value-span representation. -/
noncomputable def quotientActualSpanEquiv (hF : IsActualCovariantFamily rho factor F)
    (hH : IsActualCovariantFamily sigma factor H) (P : V →ₗ[K] W)
    (hPF : ∀ x, H x = P (F x)) :
    (hF.onActualValueSpan.quotient (LinearMap.ker (actualSpanMap P hPF))
      (hF.actualSpan_ker_stable hH P hPF)).Equiv hH.onActualValueSpan :=
  .mk ((actualSpanMap P hPF).quotKerEquivOfSurjective
    (actualSpanMap_surjective P hPF)) fun g ↦ by
      ext v
      exact hF.intertwines_on_actualValueSpan hH P hPF g v v.property

end RingQuotient

section SemiringEquiv

variable [Semiring K] [Group G] [MulAction G X]
  [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W]

variable {rho : Representation K G V} {sigma : Representation K G W}
  {factor : G → X → K} {F : X → V} {H : X → W}

/-- If the comparison is injective on the observable value span, it identifies the two actual
representations. -/
noncomputable def actualSpanEquivOfInjective (hF : IsActualCovariantFamily rho factor F)
    (hH : IsActualCovariantFamily sigma factor H) (P : V →ₗ[K] W)
    (hPF : ∀ x, H x = P (F x)) (hP : Function.Injective (actualSpanMap P hPF)) :
    hF.onActualValueSpan.Equiv hH.onActualValueSpan :=
  .mk (LinearEquiv.ofBijective (actualSpanMap P hPF)
    ⟨hP, actualSpanMap_surjective P hPF⟩) fun g ↦ by
        ext v
        exact hF.intertwines_on_actualValueSpan hH P hPF g v v.property

end SemiringEquiv

end IsActualCovariantFamily

section Generators

variable {R H A B : Type*} [Semiring R] [Group H]
  [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
  {rho : Representation R H A} {sigma : Representation R H B}

/-- An intertwining identity on a set of group generators extends to its subgroup closure. -/
lemma intertwines_of_mem_closure (s : Set H) (P : A →ₗ[R] B)
    (hP : ∀ g ∈ s, ∀ v, P (rho g v) = sigma g (P v)) {g : H}
    (hg : g ∈ Subgroup.closure s) (v : A) : P (rho g v) = sigma g (P v) := by
  revert v
  induction hg using Subgroup.closure_induction with
  | one => intro v; simp
  | mem g hg => exact hP g hg
  | mul g h _ _ ihg ihh =>
      intro v
      rw [map_mul, map_mul]
      change P (rho g (rho h v)) = sigma g (sigma h (P v))
      rw [ihg (rho h v), ihh v]
  | inv g _ ih =>
      intro v
      apply (sigma.apply_bijective g).injective
      rw [sigma.self_inv_apply, ← ih (rho g⁻¹ v), rho.self_inv_apply]

/-- For `SL(2, ℤ)`, checking the `S` and `T` equations suffices for every group element. The
two representations may act on different coefficient spaces, so this covers rectangular
projections and maps between distinct observable spans. -/
lemma intertwines_SL2Z_of_S_T
    {rho : Representation R SL(2, ℤ) A} {sigma : Representation R SL(2, ℤ) B} (P : A →ₗ[R] B)
    (hS : ∀ v, P (rho ModularGroup.S v) = sigma ModularGroup.S (P v))
    (hT : ∀ v, P (rho ModularGroup.T v) = sigma ModularGroup.T (P v))
    (g : SL(2, ℤ)) (v : A) : P (rho g v) = sigma g (P v) := by
  apply intertwines_of_mem_closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) P
  · intro u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl
    · exact hS
    · exact hT
  · simp [SpecialLinearGroup.SL2Z_generators]

end Generators

section Coordinates

variable [Field K] {iota : Type*} [Finite iota]

/-- The scalar coordinate functions of an actual family. -/
def coordinateFunction (F : X → iota → K) (i : iota) : X → K := fun x ↦ F x i

private lemma actualValueSpan_eq_top_of_linearIndependent_coordinateFunction
    (F : X → iota → K) (hli : LinearIndependent K (coordinateFunction F)) :
    actualValueSpan (K := K) F = ⊤ := by
  classical
  let _ : Fintype iota := Fintype.ofFinite iota
  by_contra hspan
  obtain ⟨f, hf, hker⟩ := (actualValueSpan (K := K) F).exists_le_ker_of_lt_top
    (lt_top_iff_ne_top.mpr hspan)
  let c : iota → K := fun i ↦ f (Pi.single i 1)
  have hsingle (v : iota → K) (i : iota) : f (Pi.single i (v i)) = c i * v i := by
    rw [show Pi.single i (v i) = v i • Pi.single i (1 : K) by
      ext
      simp [Pi.single_apply]]
    simp [c, mul_comm]
  have hrel : ∑ i, c i • coordinateFunction F i = 0 := by
    ext x
    have hx := LinearMap.mem_ker.mp (hker (mem_actualValueSpan F x))
    calc
      (∑ i, c i • coordinateFunction F i) x = f (F x) := by
        rw [← Finset.univ_sum_single (F x), map_sum]
        simp [coordinateFunction, hsingle]
      _ = 0 := hx
  have hc0 := Fintype.linearIndependent_iff.mp hli c hrel
  apply hf
  apply LinearMap.ext
  intro v
  rw [← Finset.univ_sum_single v, map_sum]
  simp [hsingle, hc0]

private lemma linearIndependent_coordinateFunction_of_actualValueSpan_eq_top
    (F : X → iota → K) (hspan : actualValueSpan (K := K) F = ⊤) :
    LinearIndependent K (coordinateFunction F) := by
  classical
  let _ : Fintype iota := Fintype.ofFinite iota
  refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
  let f : Module.Dual K (iota → K) :=
    ∑ j, c j • (LinearMap.proj j : Module.Dual K (iota → K))
  have hle : actualValueSpan (K := K) F ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    change f (F x) = 0
    have hx := congrFun hc x
    simpa [f, coordinateFunction] using hx
  have hi : Pi.single i (1 : K) ∈ LinearMap.ker f := by
    apply hle
    rw [hspan]
    exact Submodule.mem_top
  rw [LinearMap.mem_ker] at hi
  simpa [f, Pi.single_apply] using hi

/-- The coordinate functions are linearly independent exactly when the actual values span the
whole advertised coordinate space. -/
theorem linearIndependent_coordinateFunction_iff (F : X → iota → K) :
    LinearIndependent K (coordinateFunction F) ↔ actualValueSpan (K := K) F = ⊤ :=
  ⟨actualValueSpan_eq_top_of_linearIndependent_coordinateFunction F,
    linearIndependent_coordinateFunction_of_actualValueSpan_eq_top F⟩

end Coordinates

namespace IsHolomorphicSL2ZCovariantFamily

variable {ι κ : Type*} [Finite ι] [Finite κ]
  {rho : Representation ℂ SL(2, ℤ) (ι → ℂ)}
  {sigma : Representation ℂ SL(2, ℤ) (κ → ℂ)} {k : ℤ}
  {F : ℍ → ι → ℂ} {H : ℍ → κ → ℂ}

omit [Finite κ] in
/-- Independent coordinates let the observable intertwining identity extend to the advertised
ambient coefficient spaces. -/
lemma ambient_intertwines_of_linearIndependent
    (hF : IsHolomorphicSL2ZCovariantFamily rho k F)
    (hH : IsHolomorphicSL2ZCovariantFamily sigma k H)
    (P : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (hPF : ∀ τ, H τ = P (F τ))
    (hli : LinearIndependent ℂ (coordinateFunction F)) (g : SL(2, ℤ)) (v : ι → ℂ) :
    P (rho g v) = sigma g (P v) := by
  apply hF.toIsActualCovariantFamily.intertwines_on_actualValueSpan
    hH.toIsActualCovariantFamily P hPF g v
  rw [(linearIndependent_coordinateFunction_iff F).mp hli]
  exact Submodule.mem_top

/-- An invertible relabelling of a full observable coordinate family conjugates its two ambient
representations. -/
noncomputable def ambientEquivOfLinearIndependent
    (hF : IsHolomorphicSL2ZCovariantFamily rho k F)
    (hH : IsHolomorphicSL2ZCovariantFamily sigma k H)
    (P : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (hPF : ∀ τ, H τ = P (F τ))
    (hli : LinearIndependent ℂ (coordinateFunction F)) (hP : Function.Bijective P) :
    rho.Equiv sigma :=
  .mk (LinearEquiv.ofBijective P hP) fun g ↦ by
    apply LinearMap.ext
    intro v
    exact hF.ambient_intertwines_of_linearIndependent hH P hPF hli g v

end IsHolomorphicSL2ZCovariantFamily

section RepeatedTuple

variable [Semiring K] (K)

/-- The constant repeated tuple used by the translation-only counterexample. -/
def repeatedPair : Unit → K × K := fun _ ↦ (1, 1)

/-- Identity and coordinate swap agree on every value observable from the repeated tuple. -/
lemma id_eq_swap_on_repeatedPairSpan (v : K × K)
    (hv : v ∈ actualValueSpan (K := K) (repeatedPair K)) :
    (LinearMap.id : K × K →ₗ[K] K × K) v =
      (LinearEquiv.prodComm K K K).toLinearMap v := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
      obtain ⟨x, rfl⟩ := hv
      cases x
      rfl
  | zero => simp
  | add u v _ _ hu hv =>
      change u + v = u.swap + v.swap
      exact congrArg₂ (· + ·) (by simpa using hu) (by simpa using hv)
  | smul c v _ hv =>
      change c • v = c • v.swap
      exact congrArg (c • ·) (by simpa using hv)

/-- Nevertheless identity and coordinate swap are different ambient operators. -/
lemma id_ne_swap [Nontrivial K] :
    (LinearMap.id : K × K →ₗ[K] K × K) ≠ (LinearEquiv.prodComm K K K).toLinearMap := by
  intro h
  have hp := LinearMap.congr_fun h ((1, 0) : K × K)
  have : (1 : K) = 0 := congrArg Prod.fst hp
  exact one_ne_zero this

end RepeatedTuple

end TauCeti
