/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.InteriorPoleLaurent

public section

/-!
# Actual meromorphic level-one functions with prescribed interior poles

This is the public facade for the reconstruction described in
`TauCetiRoadmap/ModularFormsPartII/README.md`, accepted in TauCetiRoadmap PR #2434.
The accepted-files packet has SHA-256
`07af49ecab9ff5439b071c6110b8e71961f2cce15d0c77798e01f11d82065e32`.

It packages actual holomorphic clearing extensions, reconstructs their unique bounded
numerators, and compares admitted functions by meromorphic equality away from allowed fibres.
-/

open scoped Manifold Polynomial UpperHalfPlane

namespace TauCeti
namespace ModularForm

noncomputable section

open Finset _root_.Polynomial
open _root_.UpperHalfPlane (I ρ cuspFunction ofComplex)

/-- Equality of two polynomials can be recognized from eventual equality after substituting
the actual modular invariant near the cusp. -/
theorem Polynomial.eq_of_eventually_aeval_j_eq {P Q : ℂ[X]}
    (hPQ : ∀ᶠ z : ℍ in UpperHalfPlane.atImInfty,
      P.eval (j z) = Q.eval (j z)) : P = Q := by
  by_contra hne
  have hdiff : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hfalse : ∀ᶠ _z : ℍ in UpperHalfPlane.atImInfty, False :=
    (hPQ.and (eventually_j_not_mem_finset (P - Q).roots.toFinset)).mono
      fun z ⟨heq, havoid⟩ ↦ by
      have hzero : (P - Q).eval (j z) = 0 := by simpa using sub_eq_zero.mpr heq
      have hroot : j z ∈ (P - Q).roots := (Polynomial.mem_roots hdiff).2 hzero
      exact havoid (Multiset.mem_toFinset.mpr hroot)
  exact (hfalse.exists).elim fun _ h ↦ h

/-! ### Clearing the allowed interior poles -/

/-- The product obtained by clearing the allowed `j`-fibres.  This definition is kept separate
from the original function: an interior-pole function is not asserted to be a weak form. -/
@[expose] def InteriorPoleData.cleared (A : InteriorPoleData) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  A.denominator.eval (j z) * f z

/-- The polynomial clearing denominator has exact cusp order minus its total multiplicity. -/
theorem InteriorPoleData.meromorphicOrderAt_cuspFunction_denominator (A : InteriorPoleData) :
    meromorphicOrderAt
      (cuspFunction 1 fun z : ℍ ↦ A.denominator.eval (j z)) 0 =
        -(A.totalMultiplicity : ℤ) := by
  rw [show (fun z : ℍ ↦ A.denominator.eval (j z)) =
      ∏ a ∈ A.support, (j - fun _ ↦ a) ^ A.multiplicity a by
    funext z
    simp [InteriorPoleData.denominator_eval]]
  exact meromorphicOrderAt_cuspFunction_prod_j_sub_const_pow A.support A.multiplicity

/-- The actual meromorphic level-one functions admitted by `A` with cusp pole order at most `N`.
The definition uses explicit analytic hypotheses and never assumes a priori that the function is
rational in `j`.  In particular, an element with an interior pole is not called an `IsWeakForm`.
-/
structure InteriorPoleFunction (A : InteriorPoleData) (N : ℕ) where
  /-- The actual function on the upper half-plane. -/
  toFun : ℍ → ℂ
  /-- Level-one invariance. -/
  invariant : ∀ (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℍ),
    toFun (γ • z) = toFun z
  /-- Meromorphy at every interior point, in the ambient complex coordinate. -/
  meromorphicAt : ∀ z : ℍ, MeromorphicAt (toFun ∘ ofComplex) z
  /-- Holomorphy away from the explicitly allowed `j`-fibres. -/
  analyticAt_of_j_not_mem : ∀ z : ℍ, j z ∉ A.support → AnalyticAt ℂ (toFun ∘ ofComplex) z
  /-- The actual holomorphic extension of the cleared function.  Its values at the allowed
  fibres are part of the extension, not the totalized product `D(j) * toFun`. -/
  clearedExtension : ℍ → ℂ
  /-- The clearing extension is holomorphic on all of `ℍ`. -/
  clearedExtension_mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) clearedExtension
  /-- Away from the allowed fibres, the extension agrees with the ordinary cleared product. -/
  clearedExtension_eq : ∀ z : ℍ, j z ∉ A.support →
    clearedExtension z = A.denominator.eval (j z) * toFun z
  /-- The native cusp germ is meromorphic. -/
  meromorphicAt_cusp : MeromorphicAt (cuspFunction 1 toFun) 0
  /-- The native cusp pole order is at most `N`. -/
  cusp_order : ((-N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction 1 toFun) 0

namespace InteriorPoleFunction

variable {A : InteriorPoleData} {N : ℕ}

instance : CoeFun (_root_.TauCeti.ModularForm.InteriorPoleFunction A N)
    fun _ ↦ ℍ → ℂ := ⟨toFun⟩

/-- Equality as meromorphic functions: equality on the common regular locus.  Values assigned
by the underlying total functions at genuine poles are deliberately ignored. -/
def MeromorphicallyEq
    (F G : _root_.TauCeti.ModularForm.InteriorPoleFunction A N) : Prop :=
  ∀ z : ℍ, j z ∉ A.support → F z = G z

/-- Packet evaluation is level-one invariant because it factors through the native `j`. -/
theorem evalJ_invariant (u : InteriorPolePacket A)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℍ) :
    u.evalJ (γ • z) = u.evalJ z := by
  simp [InteriorPolePacket.evalJ]

/-- The explicitly cleared packet numerator agrees with `D(j) * evalJ` away from the allowed
fibres. -/
theorem numerator_evalJ_eq_cleared (u : InteriorPolePacket A) (z : ℍ)
    (hz : j z ∉ A.support) :
    u.numerator.eval (j z) = A.denominator.eval (j z) * u.evalJ z := by
  have hD := A.denominator_eval_ne_zero hz
  have hquot := u.numerator_eval_div_denominator hz
  simpa [InteriorPolePacket.evalJ, mul_comm] using (div_eq_iff hD).mp hquot

/-- Promote a bounded packet to an actual admitted meromorphic function once its native cusp
order bound has been established.  All interior and clearing-extension fields are constructed,
not supplied. -/
@[expose] def ofPacketWithCuspOrder (u : InteriorPolePacket A)
    (hcusp : ((-N : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (cuspFunction 1 u.evalJ) 0) :
    _root_.TauCeti.ModularForm.InteriorPoleFunction A N where
  toFun := u.evalJ
  invariant := evalJ_invariant u
  meromorphicAt := u.meromorphicAt_evalJ
  analyticAt_of_j_not_mem := u.analyticAt_evalJ_of_j_not_mem
  clearedExtension := fun z ↦ u.numerator.eval (j z)
  clearedExtension_mdifferentiable :=
    Polynomial.mdifferentiable_aeval_j (R := ℂ) u.numerator
  clearedExtension_eq := fun z hz ↦ numerator_evalJ_eq_cleared u z hz
  meromorphicAt_cusp := u.meromorphicAt_cusp_evalJ
  cusp_order := hcusp

/-- Every packet with polynomial part of degree at most `N` reconstructs an actual admitted
meromorphic level-one function, with no additional cusp-order hypothesis. -/
@[expose] def ofPacket (u : InteriorPolePacket A) (hu : u.polynomialPart.natDegree ≤ N) :
    _root_.TauCeti.ModularForm.InteriorPoleFunction A N :=
  ofPacketWithCuspOrder u (u.cusp_order_of_natDegree_le hu)

/-- Every independent complete packet reconstructs an actual admitted meromorphic function.
Its cusp degree bound is automatic from the explicit descending polynomial. -/
@[expose] noncomputable def ofComplete (u : CompletePacket A N) :
    _root_.TauCeti.ModularForm.InteriorPoleFunction A N :=
  ofPacket (InteriorPolePacket.ofComplete u) (by
    rw [InteriorPolePacket.ofComplete_polynomialPart]
    exact descendingPolynomial_natDegree_le N (inverseCuspTransport N u.cusp))

@[simp]
theorem ofPacket_apply (u : InteriorPolePacket A) (hu : u.polynomialPart.natDegree ≤ N)
    (z : ℍ) : ofPacket u hu z = u.evalJ z := by
  simp [ofPacket, ofPacketWithCuspOrder]

@[simp]
theorem ofComplete_apply (u : CompletePacket A N) (z : ℍ) :
    ofComplete u z = (InteriorPolePacket.ofComplete u).evalJ z := by simp [ofComplete]

/-- The actual admitted function reconstructed from a complete packet has exactly the
prescribed native cusp coefficients. -/
theorem ofComplete_cusp_coeff (u : CompletePacket A N) (i : Fin (N + 1)) :
    (UpperHalfPlane.laurentQExpansion 1 (ofComplete u)).coeff
        (CompletePacket.cuspExponent N i) = u.cusp i :=
  InteriorPolePacket.ofComplete_cusp_coeff u i

/-- Finite recognition for reconstructed actual functions: intrinsic interior coefficients
together with the native cusp coefficients `q⁻ᴺ, ..., q⁰` determine the complete packet. -/
theorem completePacket_eq_of_interior_and_ofComplete_cusp_coeff
    {u v : CompletePacket A N} (hinterior : u.interior = v.interior)
    (hcusp : ∀ i : Fin (N + 1),
      (UpperHalfPlane.laurentQExpansion 1 (ofComplete u)).coeff
          (CompletePacket.cuspExponent N i) =
        (UpperHalfPlane.laurentQExpansion 1 (ofComplete v)).coeff
          (CompletePacket.cuspExponent N i)) :
    u = v := by
  apply CompletePacket.ext hinterior
  funext i
  rw [← ofComplete_cusp_coeff u i, ← ofComplete_cusp_coeff v i]
  exact hcusp i

/-- Equal finite recognition data give meromorphically equal reconstructed actual functions. -/
theorem ofComplete_meromorphicallyEq_of_finite_data
    {u v : CompletePacket A N} (hinterior : u.interior = v.interior)
    (hcusp : ∀ i : Fin (N + 1),
      (UpperHalfPlane.laurentQExpansion 1 (ofComplete u)).coeff
          (CompletePacket.cuspExponent N i) =
        (UpperHalfPlane.laurentQExpansion 1 (ofComplete v)).coeff
          (CompletePacket.cuspExponent N i)) :
    @MeromorphicallyEq A N (ofComplete u) (ofComplete v) := by
  rw [completePacket_eq_of_interior_and_ofComplete_cusp_coeff hinterior hcusp]
  intro z hz
  rfl

@[simp]
theorem ofPacketWithCuspOrder_apply (u : InteriorPolePacket A)
    (hcusp : ((-N : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (cuspFunction 1 u.evalJ) 0) (z : ℍ) :
    ofPacketWithCuspOrder u hcusp z = u.evalJ z := by
  simp [ofPacketWithCuspOrder]

@[simp]
theorem ofPacketWithCuspOrder_clearedExtension (u : InteriorPolePacket A)
    (hcusp : ((-N : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (cuspFunction 1 u.evalJ) 0) :
    (ofPacketWithCuspOrder u hcusp).clearedExtension =
      fun z ↦ u.numerator.eval (j z) := by
  simp [ofPacketWithCuspOrder]

@[ext]
theorem ext {F G : _root_.TauCeti.ModularForm.InteriorPoleFunction A N}
    (h : ∀ z, F z = G z)
    (hG : F.clearedExtension = G.clearedExtension) : F = G := by
  cases F
  cases G
  simp_all
  exact funext h

theorem meromorphicallyEq_refl
    (F : _root_.TauCeti.ModularForm.InteriorPoleFunction A N) :
    @MeromorphicallyEq A N F F := by
  intro z hz
  rfl

theorem meromorphicallyEq_symm
    {F G : _root_.TauCeti.ModularForm.InteriorPoleFunction A N}
    (h : @MeromorphicallyEq A N F G) : @MeromorphicallyEq A N G F := by
  intro z hz
  exact (h z hz).symm

theorem meromorphicallyEq_trans
    {F G K : _root_.TauCeti.ModularForm.InteriorPoleFunction A N}
    (hFG : @MeromorphicallyEq A N F G) (hGK : @MeromorphicallyEq A N G K) :
    @MeromorphicallyEq A N F K := by
  unfold MeromorphicallyEq at hFG hGK ⊢
  intro z hz
  exact (hFG z hz).trans (hGK z hz)

/-- The setoid of actual admitted functions modulo meromorphic equality. -/
@[expose] protected def setoid (A : InteriorPoleData) (N : ℕ) :
    Setoid (_root_.TauCeti.ModularForm.InteriorPoleFunction A N) where
  r := @MeromorphicallyEq A N
  iseqv := ⟨@meromorphicallyEq_refl A N, @meromorphicallyEq_symm A N,
    @meromorphicallyEq_trans A N⟩

/-- Clearing an admitted function is level-one invariant, derived rather than stored as a
redundant hypothesis. -/
theorem cleared_invariant
    (F : _root_.TauCeti.ModularForm.InteriorPoleFunction A N)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℍ) :
    A.cleared F (γ • z) = A.cleared F z := by
  simp only [InteriorPoleData.cleared, j_smul_SL2Z, F.invariant]

/-- The ordinary cleared product has a native meromorphic cusp germ. -/
theorem meromorphicAt_cusp_clearedProduct
    (F : _root_.TauCeti.ModularForm.InteriorPoleFunction A N) :
    MeromorphicAt (cuspFunction 1 (A.cleared F)) 0 := by
  have hD := Polynomial.meromorphicAt_cuspFunction_aeval_j (R := ℂ) A.denominator
  have hD' : MeromorphicAt
      (cuspFunction 1 fun z : ℍ ↦ A.denominator.eval (j z)) 0 := by
    simpa [Polynomial.aeval_def] using hD
  have hmul := UpperHalfPlane.meromorphicAt_cuspFunction_mul hD' F.meromorphicAt_cusp
  change MeromorphicAt
    (cuspFunction 1 ((fun z : ℍ ↦ A.denominator.eval (j z)) * F.toFun)) 0
  exact hmul

/-- Sufficiently high at the cusp, the actual holomorphic extension agrees with the ordinary
cleared product, since the finite collection of allowed `j`-values is avoided there. -/
theorem clearedExtension_eventuallyEq_clearedProduct
    (F : _root_.TauCeti.ModularForm.InteriorPoleFunction A N) :
    F.clearedExtension =ᶠ[UpperHalfPlane.atImInfty] A.cleared F := by
  exact (eventually_j_not_mem_finset A.support).mono fun z hz ↦
    F.clearedExtension_eq z hz

open Filter Topology in
private theorem eq_of_mdifferentiable_of_eventuallyEq_atImInfty
    {f g : ℍ → ℂ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g)
    (hfg : f =ᶠ[UpperHalfPlane.atImInfty] g) : f = g := by
  let F : ℂ → ℂ := f ∘ ofComplex
  let G : ℂ → ℂ := g ∘ ofComplex
  have hF : AnalyticOnNhd ℂ F UpperHalfPlane.upperHalfPlaneSet := by
    simpa [F] using
      (UpperHalfPlane.mdifferentiable_iff.mp hf).analyticOnNhd
        UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hG : AnalyticOnNhd ℂ G UpperHalfPlane.upperHalfPlaneSet := by
    simpa [G] using
      (UpperHalfPlane.mdifferentiable_iff.mp hg).analyticOnNhd
        UpperHalfPlane.isOpen_upperHalfPlaneSet
  obtain ⟨B, hB⟩ := (UpperHalfPlane.atImInfty_mem _).mp hfg.eventually
  let z₀ : ℂ := ⟨0, max B 0 + 1⟩
  have hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet := by
    simp only [z₀, UpperHalfPlane.upperHalfPlaneSet, Set.mem_ofPred_eq]
    exact lt_add_of_le_of_pos (le_max_right B 0) zero_lt_one
  have hBz₀ : B < z₀.im := by
    simp only [z₀]
    exact lt_add_of_le_of_pos (le_max_left B 0) zero_lt_one
  have hopen : IsOpen {w : ℂ | B < w.im} :=
    isOpen_lt continuous_const Complex.continuous_im
  have hlocal : F =ᶠ[nhds z₀] G := by
    filter_upwards [hopen.mem_nhds hBz₀,
      UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz₀] with w hBw hw
    have hwpos : 0 < w.im := hw
    have hB' : B ≤ (ofComplex w).im := by
      simpa [UpperHalfPlane.ofComplex_apply_of_im_pos hwpos] using le_of_lt hBw
    simpa [F, G, UpperHalfPlane.ofComplex_apply_of_im_pos hwpos] using hB (ofComplex w) hB'
  have heq := hF.eqOn_of_preconnected_of_eventuallyEq hG
    (convex_halfSpace_im_gt 0).isPreconnected hz₀ hlocal
  funext z
  simpa [F, G, UpperHalfPlane.ofComplex_apply_of_im_pos z.im_pos] using heq z.im_pos

/-- The genuine holomorphic clearing extension is level-one invariant.  This is derived from
its agreement with the invariant cleared product on a cusp horodisc and analytic uniqueness;
no value of the totalized product at an allowed fibre is used. -/
theorem clearedExtension_invariant
    (F : _root_.TauCeti.ModularForm.InteriorPoleFunction A N)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℍ) :
    F.clearedExtension (γ • z) = F.clearedExtension z := by
  have hγmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ : ℍ ↦ γ • τ) := by
    simpa only [Matrix.SpecialLinearGroup.mapGL_smul] using
      UpperHalfPlane.mdifferentiable_smul
        (g := Matrix.SpecialLinearGroup.mapGL ℝ γ) (by simp)
  have hGγmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
      (fun τ : ℍ ↦ F.clearedExtension (γ • τ)) :=
    F.clearedExtension_mdifferentiable.comp hγmd
  apply congrFun (eq_of_mdifferentiable_of_eventuallyEq_atImInfty
    hGγmd F.clearedExtension_mdifferentiable ?_) z
  exact (eventually_j_not_mem_finset A.support).mono fun τ hτ ↦ by
    have hγτ : j (γ • τ) ∉ A.support := by simpa only [j_smul_SL2Z] using hτ
    change F.clearedExtension (γ • τ) = F.clearedExtension τ
    rw [F.clearedExtension_eq (γ • τ) hγτ, F.clearedExtension_eq τ hτ]
    simp only [j_smul_SL2Z, F.invariant]

/-- The native cusp germ of the actual clearing extension is derived from the original
meromorphic function and the polynomial `D(j)`. -/
theorem meromorphicAt_cusp_clearedExtension
    (F : _root_.TauCeti.ModularForm.InteriorPoleFunction A N) :
    MeromorphicAt (cuspFunction 1 F.clearedExtension) 0 :=
  meromorphicAt_cuspFunction_of_eventuallyEq_atImInfty
    F.clearedExtension_eventuallyEq_clearedProduct F.meromorphicAt_cusp_clearedProduct

/-- The actual extension and the ordinary cleared product have the same native cusp order. -/
theorem meromorphicOrderAt_clearedExtension_eq_clearedProduct
    (F : _root_.TauCeti.ModularForm.InteriorPoleFunction A N) :
    meromorphicOrderAt (cuspFunction 1 F.clearedExtension) 0 =
      meromorphicOrderAt (cuspFunction 1 (A.cleared F)) 0 := by
  apply meromorphicOrderAt_congr
  exact cuspFunction_eventuallyEq_of_eventuallyEq_atImInfty
    F.clearedExtension_eventuallyEq_clearedProduct

/-- The ordinary cleared product has cusp order equal to the sum of the denominator order and
the original meromorphic function order. -/
theorem meromorphicOrderAt_clearedProduct
    (F : _root_.TauCeti.ModularForm.InteriorPoleFunction A N) :
    meromorphicOrderAt (cuspFunction 1 (A.cleared F)) 0 =
      (-(A.totalMultiplicity : ℤ) : WithTop ℤ) +
        meromorphicOrderAt (cuspFunction 1 F) 0 := by
  have hD := Polynomial.meromorphicAt_cuspFunction_aeval_j (R := ℂ) A.denominator
  calc
    meromorphicOrderAt (cuspFunction 1 (A.cleared F)) 0 =
        meromorphicOrderAt
          (cuspFunction 1 (fun z : ℍ ↦ A.denominator.eval (j z)) *
            cuspFunction 1 F) 0 := by
      apply meromorphicOrderAt_congr
      change cuspFunction 1 (fun z : ℍ ↦ A.denominator.eval (j z) * F z) =ᶠ[
          nhdsWithin 0 {0}ᶜ]
        cuspFunction 1 (fun z : ℍ ↦ A.denominator.eval (j z)) * cuspFunction 1 F
      exact TauCeti.UpperHalfPlane.cuspFunction_map₂_eventuallyEq (· * ·)
        (fun z : ℍ ↦ A.denominator.eval (j z)) F
    _ = meromorphicOrderAt
          (cuspFunction 1 fun z : ℍ ↦ A.denominator.eval (j z)) 0 +
        meromorphicOrderAt (cuspFunction 1 F) 0 :=
      meromorphicOrderAt_mul hD F.meromorphicAt_cusp
    _ = (-(A.totalMultiplicity : ℤ) : WithTop ℤ) +
        meromorphicOrderAt (cuspFunction 1 F) 0 := by
      rw [A.meromorphicOrderAt_cuspFunction_denominator]

/-- Clearing `M` allowed interior poles can worsen the cusp order by exactly `M`; hence the
actual holomorphic extension has pole order at most `N + M`. -/
theorem clearedExtension_cusp_order
    (F : _root_.TauCeti.ModularForm.InteriorPoleFunction A N) :
    ((-(N + A.totalMultiplicity) : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (cuspFunction 1 F.clearedExtension) 0 := by
  rw [F.meromorphicOrderAt_clearedExtension_eq_clearedProduct,
    F.meromorphicOrderAt_clearedProduct]
  calc
    ((-(N + A.totalMultiplicity) : ℤ) : WithTop ℤ) =
        (-(A.totalMultiplicity : ℤ) : WithTop ℤ) + ((-N : ℤ) : WithTop ℤ) := by
          norm_cast
          omega
    _ ≤ (-(A.totalMultiplicity : ℤ) : WithTop ℤ) +
        meromorphicOrderAt (cuspFunction 1 F) 0 :=
      by simpa [add_comm] using
        add_le_add_left F.cusp_order (-(A.totalMultiplicity : ℤ) : WithTop ℤ)

end InteriorPoleFunction

/-- The actual meromorphic function space, with arbitrary total values at genuine poles
quotiented out. -/
abbrev InteriorPoleSpace (A : InteriorPoleData) (N : ℕ) :=
  Quotient (_root_.TauCeti.ModularForm.InteriorPoleFunction.setoid A N)

namespace InteriorPoleData

variable (A : InteriorPoleData) {f : ℍ → ℂ} {N : ℕ}

/-- With no allowed interior fibres, clearing poles changes nothing. -/
theorem cleared_of_support_eq_empty (hA : A.support = ∅) : A.cleared f = f := by
  funext z
  simp [cleared, A.denominator_empty hA]

/-- Clearing the allowed poles preserves level-one invariance. -/
theorem cleared_invariant
    (hinv : ∀ (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℍ),
      f (γ • z) = f z)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℍ) :
    A.cleared f (γ • z) = A.cleared f z := by
  simp only [cleared, j_smul_SL2Z, hinv]

/-- Once the specified denominator has produced an actual holomorphic level-one function, the
native polynomial-in-`j` theorem gives its bounded numerator.  The cusp-order estimate for the
cleared function is deliberately explicit here; a later theorem derives it from the original
order and `totalMultiplicity` using Laurent convolution. -/
theorem exists_bounded_numerator_for_extension (G : ℍ → ℂ)
    (hmdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G)
    (hinv : ∀ (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℍ),
      G (γ • z) = G z)
    (hmer : MeromorphicAt (cuspFunction 1 G) 0)
    (horder : ((-(N + A.totalMultiplicity) : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (cuspFunction 1 G) 0) :
    ∃ P : ℂ[X], P.natDegree ≤ N + A.totalMultiplicity ∧
      ∀ z : ℍ, P.eval (j z) = G z := by
  obtain ⟨P, hPdeg, hP⟩ := exists_natDegree_le_and_aeval_j_eq (R := ℂ) hmdiff
    hinv hmer horder fun n hn ↦
      ⟨(UpperHalfPlane.laurentQExpansion 1 G).coeff n, by simp⟩
  exact ⟨P, hPdeg, hP⟩

/-- Away from the allowed fibres, the numerator identity is the desired rational equality. -/
theorem eq_numerator_div_denominator {P : ℂ[X]}
    (hP : ∀ z : ℍ, P.eval (j z) = A.denominator.eval (j z) * f z)
    {z : ℍ} (hz : j z ∉ A.support) :
    f z = P.eval (j z) / A.denominator.eval (j z) := by
  have hD : A.denominator.eval (j z) ≠ 0 := A.denominator_eval_ne_zero hz
  apply (eq_div_iff hD).2
  simpa [mul_comm] using (hP z).symm

/-- The bounded numerator is unique.  This is uniqueness as an actual polynomial, not merely as
a rational function on a punctured set. -/
theorem bounded_numerator_unique {P Q : ℂ[X]}
    (hP : ∀ z : ℍ, P.eval (j z) = A.denominator.eval (j z) * f z)
    (hQ : ∀ z : ℍ, Q.eval (j z) = A.denominator.eval (j z) * f z) : P = Q := by
  apply aeval_j_injective (R := ℂ) (by simpa using Function.injective_id)
  funext z
  simpa using (hP z).trans (hQ z).symm

end InteriorPoleData

namespace InteriorPoleFunction

variable {A : InteriorPoleData} {N : ℕ}

/-- Numerator reconstruction for an admitted actual function, once the Laurent-order
convolution estimate for clearing the denominator has been supplied. -/
theorem exists_bounded_numerator
    (F : _root_.TauCeti.ModularForm.InteriorPoleFunction A N) :
    ∃ P : ℂ[X], P.natDegree ≤ N + A.totalMultiplicity ∧
      (∀ z : ℍ, P.eval (j z) = F.clearedExtension z) ∧
      (∀ z : ℍ, j z ∉ A.support →
        F z = P.eval (j z) / A.denominator.eval (j z)) := by
  have hex : ∃ P : ℂ[X], P.natDegree ≤ N + A.totalMultiplicity ∧
      ∀ z : ℍ, P.eval (j z) = F.clearedExtension z :=
    A.exists_bounded_numerator_for_extension F.clearedExtension
      F.clearedExtension_mdifferentiable (F.clearedExtension_invariant)
        F.meromorphicAt_cusp_clearedExtension F.clearedExtension_cusp_order
  obtain ⟨P, hPdeg, hP⟩ := hex
  refine ⟨P, hPdeg, hP, fun z hz ↦ ?_⟩
  have hD : A.denominator.eval (j z) ≠ 0 := A.denominator_eval_ne_zero hz
  apply (eq_div_iff hD).2
  simpa [mul_comm] using ((hP z).trans (F.clearedExtension_eq z hz)).symm

/-- Two admitted actual functions with the same cleared numerator are equal as meromorphic
functions, without comparing their arbitrary total values at genuine poles. -/
theorem meromorphicallyEq_of_same_numerator
    {F G : _root_.TauCeti.ModularForm.InteriorPoleFunction A N} {P : ℂ[X]}
    (hF : ∀ z : ℍ, P.eval (j z) = A.denominator.eval (j z) * F z)
    (hG : ∀ z : ℍ, P.eval (j z) = A.denominator.eval (j z) * G z) :
    @MeromorphicallyEq A N F G := by
  intro z hz
  have hD : A.denominator.eval (j z) ≠ 0 := A.denominator_eval_ne_zero hz
  calc
    F z = P.eval (j z) / A.denominator.eval (j z) := by
      apply (eq_div_iff hD).2
      simpa [mul_comm] using (hF z).symm
    _ = G z := by
      apply (div_eq_iff hD).2
      simpa [mul_comm] using hG z

/-- The canonical bounded numerator reconstructed from an admitted actual function. -/
noncomputable def reconstructedNumerator
    (F : _root_.TauCeti.ModularForm.InteriorPoleFunction A N) : ℂ[X] :=
  Classical.choose F.exists_bounded_numerator

theorem reconstructedNumerator_natDegree_le
    (F : _root_.TauCeti.ModularForm.InteriorPoleFunction A N) :
    F.reconstructedNumerator.natDegree ≤ N + A.totalMultiplicity :=
  (Classical.choose_spec F.exists_bounded_numerator).1

theorem reconstructedNumerator_aeval_j
    (F : _root_.TauCeti.ModularForm.InteriorPoleFunction A N) (z : ℍ) :
    F.reconstructedNumerator.eval (j z) = F.clearedExtension z :=
  (Classical.choose_spec F.exists_bounded_numerator).2.1 z

theorem reconstructedNumerator_div_denominator
    (F : _root_.TauCeti.ModularForm.InteriorPoleFunction A N)
    {z : ℍ} (hz : j z ∉ A.support) :
    F z = F.reconstructedNumerator.eval (j z) / A.denominator.eval (j z) :=
  (Classical.choose_spec F.exists_bounded_numerator).2.2 z hz

/-- The canonical complete coefficient packet of an admitted actual function. -/
@[expose] noncomputable def completePacket
    (F : _root_.TauCeti.ModularForm.InteriorPoleFunction A N) : CompletePacket A N :=
  CompletePacket.ofBoundedNumerator
    ⟨F.reconstructedNumerator, F.reconstructedNumerator_natDegree_le⟩

@[simp]
theorem completePacket_numerator
    (F : _root_.TauCeti.ModularForm.InteriorPoleFunction A N) :
    (InteriorPolePacket.ofComplete F.completePacket).numerator = F.reconstructedNumerator :=
  CompletePacket.ofBoundedNumerator_numerator _

/-- Every admitted actual function is meromorphically equal to reconstruction from its
canonical complete packet. -/
theorem meromorphicallyEq_ofComplete
    (F : _root_.TauCeti.ModularForm.InteriorPoleFunction A N) :
    @MeromorphicallyEq A N F (ofComplete F.completePacket) := by
  intro z hz
  calc
    F z = F.reconstructedNumerator.eval (j z) / A.denominator.eval (j z) :=
      F.reconstructedNumerator_div_denominator hz
    _ = (InteriorPolePacket.ofComplete F.completePacket).numerator.eval (j z) /
        A.denominator.eval (j z) := by rw [F.completePacket_numerator]
    _ = (InteriorPolePacket.ofComplete F.completePacket).evalJ z :=
      (InteriorPolePacket.ofComplete F.completePacket).numerator_eval_div_denominator hz
    _ = ofComplete F.completePacket z := rfl

/-- Exact local order transfers from the canonical reconstructed packet to the original actual
function as a meromorphic germ; arbitrary total values assigned at the pole are ignored. -/
theorem meromorphicOrderAt_eq_ofCompletePacket
    (F : _root_.TauCeti.ModularForm.InteriorPoleFunction A N)
    (a : ↑A.support) (z : ℍ)
    (hz : j z = a.1) (H : Fin (A.multiplicity a))
    (hmax : ∀ h : Fin (A.multiplicity a), H < h →
      (InteriorPolePacket.ofComplete F.completePacket).principalCoeff ⟨a, h⟩ = 0)
    (hH : (InteriorPolePacket.ofComplete F.completePacket).principalCoeff ⟨a, H⟩ ≠ 0)
    (hinv : MeromorphicAt
      (inverseJSubPow a.1 (H.1 + 1) ∘ ofComplex) (z : ℂ))
    {k : WithTop ℤ}
    (horder : meromorphicOrderAt
      (inverseJSubPow a.1 (H.1 + 1) ∘ ofComplex) (z : ℂ) = k)
    (hk : k ≠ ⊤) :
    meromorphicOrderAt (F.toFun ∘ ofComplex) (z : ℂ) = k := by
  have hpacket :=
    InteriorPolePacket.meromorphicOrderAt_evalJ_eq_of_inverseJSubPow
      (InteriorPolePacket.ofComplete F.completePacket)
      a z hz H hmax hH hinv horder hk
  have hne : ∀ᶠ w in nhdsWithin (z : ℂ) {(z : ℂ)}ᶜ,
      (inverseJSubPow a.1 (H.1 + 1) ∘ ofComplex) w ≠ 0 :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hinv).mp (by
      rw [horder]
      exact hk)
  have hregular := eventually_j_not_mem_support_of_inverseJSubPow_ne
    A a z (H.1 + 1) (Nat.succ_pos H.1) hz hne
  have heq : F.toFun ∘ ofComplex =ᶠ[nhdsWithin (z : ℂ) {(z : ℂ)}ᶜ]
      (InteriorPolePacket.ofComplete F.completePacket).evalJ ∘ ofComplex := by
    filter_upwards [hregular] with w hw
    exact F.meromorphicallyEq_ofComplete (ofComplex w) hw
  rw [meromorphicOrderAt_congr heq, hpacket]

/-- A largest nonzero intrinsic coefficient over `0` gives the actual function exact pole
order `3(H+1)` at `ρ`. -/
theorem meromorphicOrderAt_zero_ρ
    (F : _root_.TauCeti.ModularForm.InteriorPoleFunction A N)
    (a : ↑A.support) (ha : a.1 = 0) (H : Fin (A.multiplicity a))
    (hmax : ∀ h : Fin (A.multiplicity a), H < h →
      (InteriorPolePacket.ofComplete F.completePacket).principalCoeff ⟨a, h⟩ = 0)
    (hH : (InteriorPolePacket.ofComplete F.completePacket).principalCoeff ⟨a, H⟩ ≠ 0) :
    meromorphicOrderAt (F.toFun ∘ ofComplex) (ρ : ℂ) =
      -(3 * (H.1 + 1) : ℤ) := by
  apply F.meromorphicOrderAt_eq_ofCompletePacket a ρ (by rw [j_ρ, ha]) H hmax hH
  · exact meromorphicAt_inverseJSubPow a.1 (H.1 + 1) ρ
  · simpa [ha] using meromorphicOrderAt_inverseJSubPow_zero_ρ (H.1 + 1)
  · exact WithTop.coe_ne_top

/-- A largest nonzero intrinsic coefficient over `1728` gives the actual function exact pole
order `2(H+1)` at `i`. -/
theorem meromorphicOrderAt_1728_I
    (F : _root_.TauCeti.ModularForm.InteriorPoleFunction A N)
    (a : ↑A.support) (ha : a.1 = 1728) (H : Fin (A.multiplicity a))
    (hmax : ∀ h : Fin (A.multiplicity a), H < h →
      (InteriorPolePacket.ofComplete F.completePacket).principalCoeff ⟨a, h⟩ = 0)
    (hH : (InteriorPolePacket.ofComplete F.completePacket).principalCoeff ⟨a, H⟩ ≠ 0) :
    meromorphicOrderAt (F.toFun ∘ ofComplex) Complex.I =
      -(2 * (H.1 + 1) : ℤ) := by
  apply F.meromorphicOrderAt_eq_ofCompletePacket a I (by rw [j_I, ha]) H hmax hH
  · exact meromorphicAt_inverseJSubPow a.1 (H.1 + 1) I
  · simpa [ha] using meromorphicOrderAt_inverseJSubPow_1728_I (H.1 + 1)
  · exact WithTop.coe_ne_top

/-- At a supplied unramified point, the largest intrinsic coefficient gives the actual
function exact pole order `H+1`. -/
theorem meromorphicOrderAt_value_of_deriv_ne_zero
    (F : _root_.TauCeti.ModularForm.InteriorPoleFunction A N)
    (a : ↑A.support) (z : ℍ)
    (ha : a.1 = j z) (H : Fin (A.multiplicity a))
    (hmax : ∀ h : Fin (A.multiplicity a), H < h →
      (InteriorPolePacket.ofComplete F.completePacket).principalCoeff ⟨a, h⟩ = 0)
    (hH : (InteriorPolePacket.ofComplete F.completePacket).principalCoeff ⟨a, H⟩ ≠ 0)
    (hderiv : deriv ((j - fun _ ↦ j z) ∘ ofComplex) (z : ℂ) ≠ 0) :
    meromorphicOrderAt (F.toFun ∘ ofComplex) (z : ℂ) = -(H.1 + 1 : ℤ) := by
  apply F.meromorphicOrderAt_eq_ofCompletePacket a z ha.symm H hmax hH
  · exact meromorphicAt_inverseJSubPow a.1 (H.1 + 1) z
  · simpa [ha] using
      meromorphicOrderAt_inverseJSubPow_value_of_deriv_ne_zero z (H.1 + 1) hderiv
  · simp

/-- Complete cancellation of every intrinsic coefficient on a fibre makes the original actual
function pole-free there.  The conclusion is stated as nonnegative meromorphic order because
the underlying total function may assign an arbitrary value at the removed point. -/
theorem meromorphicOrderAt_nonneg_of_completePacket_coeff_eq_zero
    (F : _root_.TauCeti.ModularForm.InteriorPoleFunction A N)
    (a : ↑A.support) (z : ℍ)
    (hz : j z = a.1)
    (hzero : ∀ h : Fin (A.multiplicity a),
      (InteriorPolePacket.ofComplete F.completePacket).principalCoeff ⟨a, h⟩ = 0)
    (hinv : MeromorphicAt (inverseJSubPow a.1 1 ∘ ofComplex) (z : ℂ))
    (hfinite : meromorphicOrderAt
      (inverseJSubPow a.1 1 ∘ ofComplex) (z : ℂ) ≠ ⊤) :
    0 ≤ meromorphicOrderAt (F.toFun ∘ ofComplex) (z : ℂ) := by
  have hpacket :=
    InteriorPolePacket.analyticAt_evalJ_of_principalCoeff_eq_zero
      (InteriorPolePacket.ofComplete F.completePacket) a z hz hzero
  have hne : ∀ᶠ w in nhdsWithin (z : ℂ) {(z : ℂ)}ᶜ,
      (inverseJSubPow a.1 1 ∘ ofComplex) w ≠ 0 :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hinv).mp hfinite
  have hregular := eventually_j_not_mem_support_of_inverseJSubPow_ne
    A a z 1 one_pos hz hne
  have heq : F.toFun ∘ ofComplex =ᶠ[nhdsWithin (z : ℂ) {(z : ℂ)}ᶜ]
      (InteriorPolePacket.ofComplete F.completePacket).evalJ ∘ ofComplex := by
    filter_upwards [hregular] with w hw
    exact F.meromorphicallyEq_ofComplete (ofComplex w) hw
  rw [meromorphicOrderAt_congr heq]
  exact hpacket.meromorphicOrderAt_nonneg

/-- Cancellation of all intrinsic coefficients over `0` removes the actual pole at `ρ`. -/
theorem meromorphicOrderAt_nonneg_zero_ρ_of_coeff_eq_zero
    (F : _root_.TauCeti.ModularForm.InteriorPoleFunction A N)
    (a : ↑A.support) (ha : a.1 = 0)
    (hzero : ∀ h : Fin (A.multiplicity a),
      (InteriorPolePacket.ofComplete F.completePacket).principalCoeff ⟨a, h⟩ = 0) :
    0 ≤ meromorphicOrderAt (F.toFun ∘ ofComplex) (ρ : ℂ) := by
  apply F.meromorphicOrderAt_nonneg_of_completePacket_coeff_eq_zero
    a ρ (by rw [j_ρ, ha]) hzero
  · exact meromorphicAt_inverseJSubPow a.1 1 ρ
  · rw [show meromorphicOrderAt (inverseJSubPow a.1 1 ∘ ofComplex) (ρ : ℂ) = -3 by
      simpa [ha] using meromorphicOrderAt_inverseJSubPow_zero_ρ 1]
    simp

/-- Cancellation of all intrinsic coefficients over `1728` removes the actual pole at `i`. -/
theorem meromorphicOrderAt_nonneg_1728_I_of_coeff_eq_zero
    (F : _root_.TauCeti.ModularForm.InteriorPoleFunction A N)
    (a : ↑A.support) (ha : a.1 = 1728)
    (hzero : ∀ h : Fin (A.multiplicity a),
      (InteriorPolePacket.ofComplete F.completePacket).principalCoeff ⟨a, h⟩ = 0) :
    0 ≤ meromorphicOrderAt (F.toFun ∘ ofComplex) Complex.I := by
  apply F.meromorphicOrderAt_nonneg_of_completePacket_coeff_eq_zero
    a I (by rw [j_I, ha]) hzero
  · exact meromorphicAt_inverseJSubPow a.1 1 I
  · rw [show meromorphicOrderAt
        (inverseJSubPow a.1 1 ∘ ofComplex) (I : ℂ) = -2 by
      simpa [ha] using meromorphicOrderAt_inverseJSubPow_1728_I 1]
    simp

/-- At a supplied unramified point, cancellation of all intrinsic coefficients likewise
removes the actual pole. -/
theorem meromorphicOrderAt_nonneg_value_of_coeff_eq_zero
    (F : _root_.TauCeti.ModularForm.InteriorPoleFunction A N)
    (a : ↑A.support) (z : ℍ)
    (ha : a.1 = j z)
    (hzero : ∀ h : Fin (A.multiplicity a),
      (InteriorPolePacket.ofComplete F.completePacket).principalCoeff ⟨a, h⟩ = 0)
    (hderiv : deriv ((j - fun _ ↦ j z) ∘ ofComplex) (z : ℂ) ≠ 0) :
    0 ≤ meromorphicOrderAt (F.toFun ∘ ofComplex) (z : ℂ) := by
  apply F.meromorphicOrderAt_nonneg_of_completePacket_coeff_eq_zero
    a z ha.symm hzero
  · exact meromorphicAt_inverseJSubPow a.1 1 z
  · rw [show meromorphicOrderAt
        (inverseJSubPow a.1 1 ∘ ofComplex) (z : ℂ) = -1 by
      simpa [ha] using meromorphicOrderAt_inverseJSubPow_value_of_deriv_ne_zero z 1 hderiv]
    simp

/-- The intrinsic principal expansion of the reconstructed rational function is the actual
meromorphic germ of `F` on the common regular locus; no descent hypothesis is assumed. -/
theorem eq_principalPart_add_localRegularPart
    (F : _root_.TauCeti.ModularForm.InteriorPoleFunction A N)
    (a : ↑A.support) {z : ℍ} (hz : j z ∉ A.support) :
    F z = (InteriorPolePacket.ofComplete F.completePacket).principalPartAt a (j z - a.1) +
      (InteriorPolePacket.ofComplete F.completePacket).localRegularPart a (j z - a.1) := by
  calc
    F z = ofComplete F.completePacket z := F.meromorphicallyEq_ofComplete z hz
    _ = (InteriorPolePacket.ofComplete F.completePacket).eval (j z) := rfl
    _ = (InteriorPolePacket.ofComplete F.completePacket).principalPartAt a (j z - a.1) +
        (InteriorPolePacket.ofComplete F.completePacket).localRegularPart a (j z - a.1) := by
      convert InteriorPolePacket.eval_add_eq_principalPart_add_localRegularPart
        (InteriorPolePacket.ofComplete F.completePacket) a (j z - a.1) using 1
      ring

/-- Meromorphically equal admitted functions have the same reconstructed numerator. -/
theorem reconstructedNumerator_eq_of_meromorphicallyEq
    {F G : _root_.TauCeti.ModularForm.InteriorPoleFunction A N}
    (hFG : @MeromorphicallyEq A N F G) :
    F.reconstructedNumerator = G.reconstructedNumerator := by
  apply Polynomial.eq_of_eventually_aeval_j_eq
  filter_upwards [eventually_j_not_mem_finset A.support] with z hz
  calc
    F.reconstructedNumerator.eval (j z) = F.clearedExtension z :=
      F.reconstructedNumerator_aeval_j z
    _ = A.denominator.eval (j z) * F z := F.clearedExtension_eq z hz
    _ = A.denominator.eval (j z) * G z := by rw [hFG z hz]
    _ = G.clearedExtension z := (G.clearedExtension_eq z hz).symm
    _ = G.reconstructedNumerator.eval (j z) :=
      (G.reconstructedNumerator_aeval_j z).symm

/-- The canonical complete packet is well defined on meromorphic-equality classes. -/
theorem completePacket_eq_of_meromorphicallyEq
    {F G : _root_.TauCeti.ModularForm.InteriorPoleFunction A N}
    (hFG : @MeromorphicallyEq A N F G) :
    F.completePacket = G.completePacket := by
  unfold completePacket
  congr 1
  apply Subtype.ext
  exact reconstructedNumerator_eq_of_meromorphicallyEq hFG

/-- Reconstructing an actual function from complete data and reading its canonical packet
returns the original complete data. -/
@[simp]
theorem completePacket_ofComplete (u : CompletePacket A N) :
    (ofComplete u).completePacket = u := by
  have hnum : (ofComplete u).reconstructedNumerator =
      (InteriorPolePacket.ofComplete u).numerator := by
    apply aeval_j_injective (R := ℂ) (by simpa using Function.injective_id)
    funext z
    exact ((ofComplete u).reconstructedNumerator_aeval_j z).trans rfl
  have hsub :
      (⟨(ofComplete u).reconstructedNumerator,
          (ofComplete u).reconstructedNumerator_natDegree_le⟩ :
        boundedNumeratorSubmodule A N) = completeNumeratorLinearMap A N u := by
    apply Subtype.ext
    exact hnum
  unfold completePacket
  rw [hsub, CompletePacket.ofBoundedNumerator_complete]

/-- Read the canonical complete packet from a meromorphic-equality class. -/
@[expose] noncomputable def completePacketOfSpace
    (x : InteriorPoleSpace A N) : CompletePacket A N :=
  Quotient.lift completePacket
    (fun F G hFG ↦ by
      change @MeromorphicallyEq A N F G at hFG
      exact completePacket_eq_of_meromorphicallyEq hFG) x

/-- Send complete coefficient data to its reconstructed actual meromorphic-equality class. -/
@[expose] noncomputable def spaceOfComplete (u : CompletePacket A N) : InteriorPoleSpace A N :=
  Quotient.mk'' (ofComplete u)

/-- The exact global inverse between complete packets and the actual meromorphic function
space modulo meromorphic equality. -/
@[expose] noncomputable def completePacketEquivSpace (A : InteriorPoleData) (N : ℕ) :
    CompletePacket A N ≃ InteriorPoleSpace A N where
  toFun := spaceOfComplete
  invFun := completePacketOfSpace
  left_inv := fun u ↦ by
    change (ofComplete u).completePacket = u
    exact completePacket_ofComplete u
  right_inv x := by
    refine Quotient.inductionOn x ?_
    intro F
    change Quotient.mk'' (ofComplete F.completePacket) = Quotient.mk'' F
    exact (Quotient.sound F.meromorphicallyEq_ofComplete).symm

/-- The actual meromorphic quotient inherits its canonical additive structure from complete
coefficient packets through the exact global inverse above. -/
noncomputable instance instAddCommGroupInteriorPoleSpace
    (A : InteriorPoleData) (N : ℕ) : AddCommGroup (InteriorPoleSpace A N) :=
  Equiv.addCommGroup (completePacketEquivSpace A N).symm

/-- The exact global inverse as an additive equivalence. -/
@[expose] noncomputable def completePacketAddEquivSpace (A : InteriorPoleData) (N : ℕ) :
    CompletePacket A N ≃+ InteriorPoleSpace A N :=
  (Equiv.addEquiv (completePacketEquivSpace A N).symm).symm

/-- The canonical complex vector-space structure on the actual meromorphic quotient. -/
noncomputable instance instModuleInteriorPoleSpace
    (A : InteriorPoleData) (N : ℕ) : Module ℂ (InteriorPoleSpace A N) :=
  AddEquiv.module ℂ (completePacketAddEquivSpace A N).symm

/-- Complete interior and cusp data are complex-linearly equivalent to the actual meromorphic
function space modulo meromorphic equality. -/
@[expose] noncomputable def completePacketLinearEquivSpace (A : InteriorPoleData) (N : ℕ) :
    CompletePacket A N ≃ₗ[ℂ] InteriorPoleSpace A N :=
  ((completePacketAddEquivSpace A N).symm.linearEquiv ℂ).symm

/-- The actual meromorphic function space has dimension exactly `M + N + 1`. -/
theorem finrank_interiorPoleSpace (A : InteriorPoleData) (N : ℕ) :
    Module.finrank ℂ (InteriorPoleSpace A N) = A.totalMultiplicity + N + 1 := by
  rw [← LinearEquiv.finrank_eq (completePacketLinearEquivSpace A N), CompletePacket.finrank]

end InteriorPoleFunction

end
end ModularForm
end TauCeti
