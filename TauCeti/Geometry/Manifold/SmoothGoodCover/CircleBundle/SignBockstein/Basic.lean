/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.SmoothGoodCover.CircleBundle.TransitionSign
public import TauCeti.AlgebraicTopology.Cohomology.Bockstein
public import TauCeti.Geometry.Manifold.SmoothGoodCover.CircleBundle.SignBockstein.Coefficients
public import TauCeti.Topology.Covering.AssociatedBundle
public import TauCeti.Algebra.Category.ModuleCat.ZModCoefficientSequence
public import TauCeti.Data.ZMod.IntUnitsPower
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sign transitions and the integral coefficient connecting map

The coefficient comparison uses the two actual augmentations of the total Čech–singular
complex. The marking of a double cover is read through the additive sign-group equivalence;
it sends the identity to zero and the sheet switch to one.

## References

* L. I. Nicolaescu, *Lectures on the Geometry of Manifolds*, author version 2026-02-21,
  §8.2, Remark 8.2.2, pp. 350–351.
* J. P. May, *A Concise Course in Algebraic Topology*, Chapter 22, §5, p. 185, problem 2(b).
* A. Hatcher, *Algebraic Topology*, §1.3, p. 72, Proposition 1.40.
-/

public noncomputable section

open CategoryTheory AlgebraicTopology TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

section Coefficients

attribute [local instance 2000] ModuleCat.instLinear

variable {A B : ChainComplex (ModuleCat.{0} ℤ) ℕ}
  [∀ n, Projective (A.X n)] [∀ n, Projective (B.X n)]
  {S : ShortComplex (ModuleCat.{0} ℤ)}

/-- Precomposition with a chain map commutes with the coefficient connecting maps. -/
theorem linearYoneda_coefficient_δ_naturality (f : A ⟶ B) (hS : S.ShortExact) (n : ℕ) :
    (B.shortExact_map_linearYonedaObjFunctor ℤ hS).δ n (n + 1) rfl ≫
        HomologicalComplex.homologyMap
          ((ChainComplex.linearYonedaFunctor ℤ S.X₁).map f.op) (n + 1) =
      HomologicalComplex.homologyMap
          ((ChainComplex.linearYonedaFunctor ℤ S.X₃).map f.op) n ≫
        (A.shortExact_map_linearYonedaObjFunctor ℤ hS).δ n (n + 1) rfl := by
  have h := HomologicalComplex.HomologySequence.δ_naturality
    (S.mapNatTrans (_root_.ChainComplex.linearYonedaObjFunctorMap ℤ f))
    (B.shortExact_map_linearYonedaObjFunctor ℤ hS)
    (A.shortExact_map_linearYonedaObjFunctor ℤ hS) n (n + 1) rfl
  simp only [ShortComplex.mapNatTrans_τ₁, ShortComplex.mapNatTrans_τ₃,
    _root_.ChainComplex.linearYonedaObjFunctorMap_app] at h
  dsimp only [_root_.ChainComplex.linearYonedaObjFunctor,
    ChainComplex.linearYonedaFunctor, _root_.ChainComplex.linearYonedaObj,
    Functor.comp_obj, Functor.comp_map, Functor.op_obj, Functor.op_map,
    HomologicalComplex.unopFunctor_obj] at h ⊢
  exact h


end Coefficients


namespace TopCat

attribute [local instance 2000] ModuleCat.instLinear

/-- The integral mod-two Bockstein image is killed by two, for actual singular cochains. -/
theorem two_smul_singularBockstein (X : _root_.TopCat.{0})
    (R : ModuleCat.{0} ℤ) [Projective R] (n : ℕ)
    (a : X.singularCohomology R ℤ (ModuleCat.of ℤ (ULift.{0} (ZMod 2))) n) :
    (2 : ℤ) • X.singularCohomologyBockstein R ℤ
      (zmodCoefficientSequence_shortExact 2) n (n + 1) rfl a = 0 := by
  have h := X.singularCohomologyBockstein_comp R ℤ
    (zmodCoefficientSequence_shortExact 2) n (n + 1) rfl
  rw [zmodCoefficientSequence_f, _root_.ChainComplex.linearYonedaObjMap_smul,
    _root_.ChainComplex.linearYonedaObjMap_id, HomologicalComplex.homologyMap_smul,
    HomologicalComplex.homologyMap_id] at h
  have h' := ConcreteCategory.congr_hom h a
  simp only [ConcreteCategory.comp_apply, ModuleCat.hom_smul, ModuleCat.hom_id,
    LinearMap.smul_apply, LinearMap.id_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at h'
  have hi := int_smul_eq_zsmul (inferInstance : Module ℤ
    (((( _root_.TopCat.toSSet.obj X).chainComplex R).linearYonedaObj ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ))).homology (n + 1))) (2 : ℤ)
    (X.singularCohomologyBockstein R ℤ (zmodCoefficientSequence_shortExact 2)
      n (n + 1) rfl a)
  exact hi.symm.trans h'


/-- Changing the actual singular-chain coefficients commutes with the coefficient Bockstein. -/
theorem singularBockstein_chainCoefficient_naturality (X : _root_.TopCat.{0})
    {R R' : ModuleCat.{0} ℤ} [Projective R] [Projective R']
    (f : R' ⟶ R) {S : ShortComplex (ModuleCat.{0} ℤ)} (hS : S.ShortExact) (n : ℕ) :
    X.singularCohomologyBockstein R ℤ hS n (n + 1) rfl ≫
        X.singularCohomologyChainCoefficientMap ℤ S.X₁ f (n + 1) =
      X.singularCohomologyChainCoefficientMap ℤ S.X₃ f n ≫
        X.singularCohomologyBockstein R' ℤ hS n (n + 1) rfl := by
  have (i : ℕ) : Projective (((_root_.TopCat.toSSet.obj X).chainComplex R).X i) :=
    inferInstance
  have (i : ℕ) : Projective (((_root_.TopCat.toSSet.obj X).chainComplex R').X i) :=
    inferInstance
  rw [X.singularCohomologyBockstein_eq_δ R ℤ hS n (n + 1) rfl,
    X.singularCohomologyBockstein_eq_δ R' ℤ hS n (n + 1) rfl]
  exact linearYoneda_coefficient_δ_naturality
    (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map f).app (_root_.TopCat.toSSet.obj X))
    hS n

end TopCat

namespace TopCat

attribute [local instance 2000] ModuleCat.instLinear

variable {X : _root_.TopCat.{0}} {ι : Type} (U : ι → Opens X)
  (hX : ⋃ i, (U i : Set X) = Set.univ)
  (hU : ∀ (p : ℕ) (a : Fin (p + 1) → ι), (openCoverTupleIntersection U a).Nonempty →
    ContractibleSpace (openCoverTupleIntersection U a))
  {S : ShortComplex (ModuleCat.{0} ℤ)} (hS : S.ShortExact)

/-- The native nerve comparison transports the coefficient Bockstein, through both
augmentations of the common total Čech–singular complex. -/
theorem singularCohomologyBockstein_comp_nerveComparison (n : ℕ) :
    let R := ModuleCat.of ℤ ℤ
    X.singularCohomologyBockstein R ℤ hS n (n + 1) rfl ≫
        (singularCohomologyIsoOpenCoverNerveCohomology U R ℤ S.X₁ hX hU (n + 1)).hom =
      (singularCohomologyIsoOpenCoverNerveCohomology U R ℤ S.X₃ hX hU n).hom ≫
        (((openCoverNerve U).chainComplex R).shortExact_map_linearYonedaObjFunctor ℤ hS).δ
          n (n + 1) rfl := by
  let R := ModuleCat.of ℤ ℤ
  have : Projective R := ModuleCat.projective_of_free (Module.Basis.singleton Unit ℤ)
  have (i : ℕ) : Projective ((((singularChainComplexFunctor (ModuleCat ℤ)).obj R).obj X).X i) :=
    inferInstanceAs (Projective (((_root_.TopCat.toSSet.obj X).chainComplex R).X i))
  have := quasiIso_openCoverNerveTotalAugmentation U R hU
  have := _root_.ChainComplex.quasiIso_linearYonedaFunctor_map_of_projective
    (openCoverNerveTotalAugmentation U R) ℤ S.X₁
  let a := HomologicalComplex.homologyMap ((ChainComplex.linearYonedaFunctor ℤ S.X₁).map
    (openCoverNerveTotalAugmentation U R).op) (n + 1)
  let N₁ := singularCohomologyIsoOpenCoverNerveCohomology U R ℤ S.X₁ hX hU (n + 1)
  let N₃ := singularCohomologyIsoOpenCoverNerveCohomology U R ℤ S.X₃ hX hU n
  let b := HomologicalComplex.homologyMap ((ChainComplex.linearYonedaFunctor ℤ S.X₃).map
    (openCoverNerveTotalAugmentation U R).op) n
  let c₁ := HomologicalComplex.homologyMap ((ChainComplex.linearYonedaFunctor ℤ S.X₁).map
    (openCoverSingularTotalAugmentation U R).op) (n + 1)
  let c₃ := HomologicalComplex.homologyMap ((ChainComplex.linearYonedaFunctor ℤ S.X₃).map
    (openCoverSingularTotalAugmentation U R).op) n
  let d := ((openCoverSingularTotal U R).shortExact_map_linearYonedaObjFunctor ℤ hS).δ
    n (n + 1) rfl
  let dN := (((openCoverNerve U).chainComplex R).shortExact_map_linearYonedaObjFunctor ℤ hS).δ
    n (n + 1) rfl
  have h₁ : N₁.hom ≫ a = c₁ :=
    singularCohomologyIsoOpenCoverNerveCohomology_hom_comp_homologyMap
      U R ℤ S.X₁ hX hU _
  have h₃ : N₃.hom ≫ b = c₃ :=
    singularCohomologyIsoOpenCoverNerveCohomology_hom_comp_homologyMap
      U R ℤ S.X₃ hX hU _
  have hs : X.singularCohomologyBockstein R ℤ hS n (n + 1) rfl ≫ c₁ = c₃ ≫ d :=
    (congrArg (· ≫ c₁) (X.singularCohomologyBockstein_eq_δ R ℤ hS n (n + 1) rfl)).trans
      (linearYoneda_coefficient_δ_naturality (openCoverSingularTotalAugmentation U R) hS n)
  have hn : dN ≫ a = b ≫ d :=
    linearYoneda_coefficient_δ_naturality (openCoverNerveTotalAugmentation U R) hS n
  apply (cancel_mono a).1
  exact (Category.assoc _ _ _).trans <|
    (congrArg (X.singularCohomologyBockstein R ℤ hS n (n + 1) rfl ≫ ·) h₁).trans <|
    hs.trans <| (congrArg (· ≫ d) h₃.symm).trans <|
    (Category.assoc _ _ _).trans <| (congrArg (N₃.hom ≫ ·) hn.symm).trans
      (Category.assoc _ _ _).symm


end TopCat

namespace SignLine

/-- The half-integer inclusion in the coefficient comparison. -/
def halfInteger : ULift.{0} ℤ →+ ℝ where
  toFun z := z.down / 2
  map_zero' := by simp
  map_add' a b := by simp [add_div]

/-- Twice an integer is sent to the ordinary integral inclusion. -/
theorem halfInteger_two (z : ULift.{0} ℤ) :
    halfInteger (2 • z) = (z.down : ℝ) := by
  simp [halfInteger, nsmul_eq_mul]

/-- Reduction modulo two followed by the sign angle is the half-integer quotient. -/
theorem toAddCircle_reduction_half (z : ULift.{0} ℤ) :
    ZMod.toAddCircle (z.down : ZMod 2) = (halfInteger z : UnitAddCircle) := by
  rw [ZMod.toAddCircle_intCast]
  rfl

/-- The coefficient diagram from multiplication by two to the exponential sequence, with
components the integral identity, the half-integer inclusion, and the sign angle. -/
@[expose] def halfCoefficientMap :
    (zmodCoefficientSequence.{0} 2).map (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}) ⟶
      AddCommGrpCat.addCircleShortComplex (1 : ℝ) where
  τ₁ := AddCommGrpCat.ofHom AddEquiv.ulift.toAddMonoidHom
  τ₂ := AddCommGrpCat.ofHom halfInteger
  τ₃ := AddCommGrpCat.ofHom (ZMod.toAddCircle.comp AddEquiv.ulift.toAddMonoidHom)
  comm₁₂ := by
    ext z
    change (z.down : ℤ) • (1 : ℝ) = halfInteger ((2 : ℤ) • z)
    simp [halfInteger, zsmul_eq_mul]
  comm₂₃ := by
    ext z
    change (halfInteger z : UnitAddCircle) = ZMod.toAddCircle (z.down : ZMod 2)
    exact (toAddCircle_reduction_half z).symm

/-- The nontrivial mod-two character is precisely the negative unit circle element. -/
theorem toCircle_one : ZMod.toCircle (1 : ZMod 2) = (-1 : Circle) := by
  apply Subtype.ext
  change (ZMod.toCircle ((1 : ℤ) : ZMod 2) : ℂ) = (-1 : ℂ)
  rw [ZMod.toCircle_intCast]
  simp only [Int.cast_one, Nat.cast_ofNat, mul_one]
  rw [show 2 * (Real.pi : ℂ) * Complex.I / 2 = (Real.pi : ℂ) * Complex.I by ring]
  exact Complex.exp_pi_mul_I

/-- The circle sign character of the marked deck group. -/
@[expose] def signCircle : ℤˣ →* Circle where
  toFun u := ZMod.toCircle (additiveIntUnitsAddEquiv (Additive.ofMul u))
  map_one' := by simp
  map_mul' u v := by
    rw [ofMul_mul, map_add, AddChar.map_add_eq_mul]

/-- The native complex sign character, with no choice of generator. -/
def signCharacter : ℤˣ →* ℂˣ :=
  Units.map (Int.castRingHom ℂ).toMonoidHom

/-- The circle character and the complex character have the same scalar on each deck element. -/
theorem coe_signCircle_eq_signCharacter (u : ℤˣ) :
    (signCircle u : ℂ) = (signCharacter u : ℂ) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp [signCharacter]
  · simpa [signCircle, signCharacter, additiveIntUnitsAddEquiv_apply] using
      congrArg Subtype.val toCircle_one

/-- Either universal transition sign acts identically on a class killed by two. -/
theorem unit_zsmul_eq_of_two_zsmul_eq_zero {A : Type*} [AddCommGroup A]
    (a : A) (h : (2 : ℤ) • a = 0) (ε : ℤˣ) : (ε : ℤ) • a = a := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp
  · have h' : a + a = 0 := by simpa [two_zsmul] using h
    simpa using neg_eq_iff_add_eq_zero.mpr h'

section ClassRepresentatives

variable (K : CochainComplex AddCommGrpCat.{0} ℕ)

private theorem cycle_memKer (z : K.X 1) (hz : K.d 1 2 z = 0) :
    z ∈ ((K.sc 1).g.hom).ker := by
  have hn : (ComplexShape.up ℕ).next 1 = 2 :=
    (ComplexShape.up ℕ).next_eq' (by rfl)
  change K.d 1 ((ComplexShape.up ℕ).next 1) z = 0
  rw [hn]
  exact hz

def cycle (z : K.X 1) (hz : K.d 1 2 z = 0) : K.cycles 1 :=
  (K.sc 1).abCyclesIso.inv ⟨z, cycle_memKer K z hz⟩

theorem i_cycle (z : K.X 1) (hz : K.d 1 2 z = 0) :
    K.iCycles 1 (cycle K z hz) = z := by
  simpa only [cycle, HomologicalComplex.iCycles] using
    (K.sc 1).abCyclesIso_inv_apply_iCycles ⟨z, cycle_memKer K z hz⟩

theorem class_eq_of_boundary (z w : K.X 1) (hz : K.d 1 2 z = 0) (hw : K.d 1 2 w = 0)
    (b : K.X 0) (hb : z - w = K.d 0 1 b) :
    K.homologyπ 1 (cycle K z hz) = K.homologyπ 1 (cycle K w hw) := by
  have hi := (AddCommGrpCat.mono_iff_injective (K.iCycles 1)).mp inferInstance
  have hd : K.iCycles 1 (K.toCycles 0 1 b) = K.d 0 1 b := by
    simpa only [ConcreteCategory.comp_apply] using
      ConcreteCategory.congr_hom (K.toCycles_i 0 1) b
  have h : cycle K z hz - cycle K w hw = K.toCycles 0 1 b := by
    apply hi
    rw [map_sub, i_cycle, i_cycle, hd]
    exact hb
  apply sub_eq_zero.mp
  rw [← map_sub, h]
  simpa only [ConcreteCategory.comp_apply, AddCommGrpCat.zero_apply] using
    ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ 0 1) b


/-- A cochain map carries an actual cycle representative to the representative of its image. -/
theorem homologyMap_cycle_eq (L : CochainComplex AddCommGrpCat.{0} ℕ) (φ : K ⟶ L)
    (z : K.X 1) (w : L.X 1) (hz : K.d 1 2 z = 0) (hw : L.d 1 2 w = 0)
    (hφ : φ.f 1 z = w) :
    HomologicalComplex.homologyMap φ 1 (K.homologyπ 1 (cycle K z hz)) =
      L.homologyπ 1 (cycle L w hw) := by
  have hc : HomologicalComplex.cyclesMap φ 1 (cycle K z hz) = cycle L w hw := by
    apply (AddCommGrpCat.mono_iff_injective (L.iCycles 1)).mp inferInstance
    calc
      _ = φ.f 1 z := by
        simpa only [ConcreteCategory.comp_apply, i_cycle] using
          ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i φ 1) (cycle K z hz)
      _ = w := hφ
      _ = _ := (i_cycle L w hw).symm
  simpa only [ConcreteCategory.comp_apply, hc] using
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality φ 1) (cycle K z hz)

end ClassRepresentatives

section GoodCoverSections

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  {M E : Type} [TopologicalSpace M] [TopologicalSpace E] [ChartedSpace HM M]
  [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M] [IM.Boundaryless]
  [MulAction ℤˣ E] {q : E → M} (hq : IsQuotientCoveringMap q ℤˣ)

/-- A good cover subordinate to actual local sections of the supplied marked cover. -/
theorem exists_smoothGoodCover_localSections :
    ∃ (C : SmoothGoodCover IM (M := M)) (e : C.Index → E),
      ∀ a, (C.openSet a : Set M) ⊆ (hq.isLocalHomeomorph.localInverseAt (e a)).source := by
  have hcover : ∀ x : M, ∃ e : E, x ∈ (hq.isLocalHomeomorph.localInverseAt e).source := by
    intro x
    obtain ⟨e, rfl⟩ := hq.surjective x
    exact ⟨e, hq.isLocalHomeomorph.apply_self_mem_localInverseAt_source⟩
  obtain ⟨C, hC⟩ := exists_smoothGoodCover_refining (I := IM)
    (fun e : E ↦ (⟨(hq.isLocalHomeomorph.localInverseAt e).source,
      (hq.isLocalHomeomorph.localInverseAt e).open_source⟩ : Opens M)) hcover
  choose e he using hC
  exact ⟨C, e, he⟩


end GoodCoverSections

variable {E M : Type*} [TopologicalSpace E] [TopologicalSpace M]
  [MulAction ℤˣ E] {q : E → M} (hq : IsQuotientCoveringMap q ℤˣ)

/-- The bit of the actual marked deck change between two local sections. -/
@[expose] def deckBit (e e' : E) (x : M) : ZMod 2 :=
  additiveIntUnitsAddEquiv (Additive.ofMul (hq.deckChange e e' x))

/-- A local section has zero deck-change bit relative to itself. -/
@[simp]
theorem deckBit_self (e : E) (x : M) : deckBit hq e e x = 0 := by
  simp [deckBit]

/-- The sheet switch has bit one, using the supplied action on the actual fiber. -/
@[simp]
theorem deckBit_sheetSwitch (e : E) : deckBit hq e ((-1 : ℤˣ) • e) (q e) = 1 := by
  simp [deckBit]

/-- The ordered local deck changes give the additive mod-two cocycle identity. -/
theorem deckBit_add_deckBit (e e' e'' : E) {x : M}
    (hx : x ∈ (hq.isLocalHomeomorph.localInverseAt e).source ∩
      (hq.isLocalHomeomorph.localInverseAt e').source ∩
      (hq.isLocalHomeomorph.localInverseAt e'').source) :
    deckBit hq e' e'' x + deckBit hq e e' x = deckBit hq e e'' x := by
  rw [deckBit, deckBit, ← map_add, ← ofMul_mul, hq.deckChange_mul_deckChange hx]
  rfl

/-- Deck bits are locally constant on the actual overlap of the two local sections. -/
theorem eventually_deckBit_eq (e e' : E) {x : M}
    (hx : x ∈ (hq.isLocalHomeomorph.localInverseAt e).source ∩
      (hq.isLocalHomeomorph.localInverseAt e').source) :
    ∀ᶠ y in nhds x, deckBit hq e e' y = deckBit hq e e' x :=
  (hq.eventually_deckChange_eq hx).mono fun _ h ↦
    congrArg (fun g : ℤˣ ↦ additiveIntUnitsAddEquiv (Additive.ofMul g)) h

/-- Changing the actual local lifts changes the marked deck cochain by their gauge coboundary. -/
theorem deckBit_sub_eq_gauge (e₀ e₁ f₀ f₁ : E) {x : M}
    (he₀ : x ∈ (hq.isLocalHomeomorph.localInverseAt e₀).source)
    (he₁ : x ∈ (hq.isLocalHomeomorph.localInverseAt e₁).source)
    (hf₀ : x ∈ (hq.isLocalHomeomorph.localInverseAt f₀).source)
    (hf₁ : x ∈ (hq.isLocalHomeomorph.localInverseAt f₁).source) :
    deckBit hq f₀ f₁ x - deckBit hq e₀ e₁ x =
      deckBit hq e₁ f₁ x - deckBit hq e₀ f₀ x := by
  apply sub_eq_sub_iff_add_eq_add.mpr
  exact (deckBit_add_deckBit hq e₀ f₀ f₁ ⟨⟨he₀, hf₀⟩, hf₁⟩).trans
    (deckBit_add_deckBit hq e₀ e₁ f₁ ⟨⟨he₀, he₁⟩, hf₁⟩).symm

section MarkedMonodromy

variable {x : M}

/-- The mod-two character of the actual marked monodromy, with the opposite action explicit. -/
@[expose]
def monodromyBitHom (e : q ⁻¹' {x}) : FundamentalGroup M x →* Multiplicative (ZMod 2) where
  toFun γ := Multiplicative.ofAdd
    (additiveIntUnitsAddEquiv (Additive.ofMul (hq.fundamentalGroupToMulOpposite e γ).unop))
  map_one' := by
    change additiveIntUnitsAddEquiv
      (Additive.ofMul (hq.fundamentalGroupToMulOpposite e 1).unop) = 0
    rw [map_one]
    simp
  map_mul' γ γ' := by
    change additiveIntUnitsAddEquiv
        (Additive.ofMul (hq.fundamentalGroupToMulOpposite e (γ * γ')).unop) =
      additiveIntUnitsAddEquiv (Additive.ofMul (hq.fundamentalGroupToMulOpposite e γ).unop) +
        additiveIntUnitsAddEquiv (Additive.ofMul (hq.fundamentalGroupToMulOpposite e γ').unop)
    rw [map_mul, MulOpposite.unop_mul, ofMul_mul, map_add]
    exact add_comm _ _

/-- Commutativity of the marked group makes the character independent of the starting sheet. -/
theorem monodromyBitHom_eq (e e' : q ⁻¹' {x}) :
    monodromyBitHom hq e = monodromyBitHom hq e' := by
  ext γ
  change Multiplicative.ofAdd (additiveIntUnitsAddEquiv
      (Additive.ofMul (hq.fundamentalGroupToMulOpposite e γ).unop)) = _
  rw [hq.fundamentalGroupToMulOpposite_eq e e']
  rfl

/-- An actual sheet-switching lift has marked mod-two monodromy one. -/
theorem monodromyBitHom_sheetSwitch (e : q ⁻¹' {x}) (γ : FundamentalGroup M x)
    (hγ : (hq.isCoveringMap.monodromy γ.asHom e : E) = (-1 : ℤˣ) • (e : E)) :
    (monodromyBitHom hq e γ).toAdd = 1 := by
  have h : hq.fundamentalGroupToMulOpposite e γ = MulOpposite.op (-1 : ℤˣ) :=
    hq.fundamentalGroupToMulOpposite_apply_eq_iff.mpr hγ.symm
  change additiveIntUnitsAddEquiv
    (Additive.ofMul (hq.fundamentalGroupToMulOpposite e γ).unop) = 1
  rw [h]
  simp


end MarkedMonodromy

section CechDeckCocycle

open CategoryTheory.Limits

variable {E M : Type} [TopologicalSpace E] [TopologicalSpace M]
  [MulAction ℤˣ E] {q : E → M} (hq : IsQuotientCoveringMap q ℤˣ)
  {ι : Type} (U : ι → Opens (_root_.TopCat.of M)) (e : ι → E)
  (he : ∀ i, (U i : Set M) ⊆ (hq.isLocalHomeomorph.localInverseAt (e i)).source)

/-- The actual locally constant lifted deck bit on a tuple overlap. -/
@[expose] def deckCechComponent (a : Fin 2 → ι) :
    LocallyConstant ↥(∏ᶜ fun j ↦ U (a j) : Opens (_root_.TopCat.of M))
      (ULift.{0} (ZMod 2)) where
  toFun x := ULift.up (deckBit hq (e (a 0)) (e (a 1)) x)
  isLocallyConstant := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    have hx₀ := he (a 0) ((leOfHom (Pi.π (fun j ↦ U (a j)) 0)) x.property)
    have hx₁ := he (a 1) ((leOfHom (Pi.π (fun j ↦ U (a j)) 1)) x.property)
    have h : ∀ᶠ y : ↥(∏ᶜ fun j ↦ U (a j) : Opens (_root_.TopCat.of M)) in nhds x,
        deckBit hq (e (a 0)) (e (a 1)) (y : M) =
        deckBit hq (e (a 0)) (e (a 1)) x :=
      Filter.Tendsto.eventually continuous_subtypeVal.continuousAt
        (eventually_deckBit_eq hq (e (a 0)) (e (a 1)) ⟨hx₀, hx₁⟩)
    exact h.mono fun _ h ↦ congrArg ULift.up h

/-- The degree-one Čech cochain of the marked cover, in actual overlap coordinates. -/
def deckCechOne :
    ((cechComplexFunctor U).obj
      ((_root_.TopCat.of M).locallyConstantAddCommGrpSheaf (ULift.{0} (ZMod 2))).obj).X 1 :=
  (TauCeti.CategoryTheory.cechXIso U
      ((_root_.TopCat.of M).locallyConstantAddCommGrpSheaf (ULift.{0} (ZMod 2))).obj 1).inv
    ((Concrete.productEquiv _).symm (deckCechComponent hq U e he))

/-- The Čech product coordinate is the actual deck-bit function on that overlap. -/
theorem deckCechOne_component (a : Fin 2 → ι) :
    TopCat.cechLocallyConstantComponent U (ULift.{0} (ZMod 2)) a
        (deckCechOne hq U e he) = deckCechComponent hq U e he a := by
  erw [TopCat.cechLocallyConstantComponent_apply, deckCechOne, Iso.inv_hom_id_apply,
    Concrete.productEquiv_symm_apply_π]

/-- The actual deck-change identity closes the Čech cochain, without a cohomology assumption. -/
theorem deckCechOne_d :
    ((cechComplexFunctor U).obj
      ((_root_.TopCat.of M).locallyConstantAddCommGrpSheaf (ULift.{0} (ZMod 2))).obj).d 1 2
      (deckCechOne hq U e he) = 0 := by
  apply TopCat.cechLocallyConstantComponent_ext (R := ULift.{0} (ZMod 2))
  intro a
  rw [TopCat.cechLocallyConstantComponent_d, Fin.sum_univ_three]
  erw [map_zero]
  apply LocallyConstant.ext
  intro x
  erw [add_apply, add_apply, zero_apply]
  simp only [smul_apply, LocallyConstant.coe_comap_apply]
  erw [deckCechOne_component, deckCechOne_component, deckCechOne_component]
  apply ULift.down_injective
  have hx (j : Fin 3) := he (a j) ((leOfHom (Pi.π (fun j ↦ U (a j)) j)) x.property)
  have h := deckBit_add_deckBit hq (e (a 0)) (e (a 1)) (e (a 2))
    ⟨⟨hx 0, hx 1⟩, hx 2⟩
  have hz : deckBit hq (e (a 1)) (e (a 2)) x - deckBit hq (e (a 0)) (e (a 2)) x +
      deckBit hq (e (a 0)) (e (a 1)) x = 0 := by
    calc _ = (deckBit hq (e (a 1)) (e (a 2)) x +
        deckBit hq (e (a 0)) (e (a 1)) x) - deckBit hq (e (a 0)) (e (a 2)) x := by abel
      _ = 0 := sub_eq_zero.mpr h
  have hface : (2 : Fin 3).succAbove (1 : Fin 2) = 1 := by decide
  (convert hz using 1; simp [deckCechComponent, sub_eq_add_neg, hface]; rfl)

/-- The actual degree-one Čech class of the marked cover. -/
@[expose] def deckCechClass :
    ((cechComplexFunctor U).obj
      ((_root_.TopCat.of M).locallyConstantAddCommGrpSheaf (ULift.{0} (ZMod 2))).obj).homology 1 :=
  let K := (cechComplexFunctor U).obj
    ((_root_.TopCat.of M).locallyConstantAddCommGrpSheaf (ULift.{0} (ZMod 2))).obj
  K.homologyπ 1 (cycle K (deckCechOne hq U e he) (deckCechOne_d hq U e he))

/-- The singular class obtained through the same native Čech–nerve comparison. -/
@[expose] def deckSingularClass (hU : ⋃ i, (U i : Set M) = Set.univ)
    (hcontractible : ∀ (p : ℕ) (a : Fin (p + 1) → ι),
      (TopCat.openCoverTupleIntersection U a).Nonempty →
        ContractibleSpace (TopCat.openCoverTupleIntersection U a)) :
    (_root_.TopCat.of M).singularCohomology (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ (ULift.{0} (ZMod 2))) 1 :=
  (TopCat.cechHomologyLocallyConstantIsoSingularCohomology
    (ULift.{0} (ZMod 2)) hU hcontractible 1).hom (deckCechClass hq U e he)

section ChangeLocalSections

variable (f : ι → E)
  (hf : ∀ i, (U i : Set M) ⊆ (hq.isLocalHomeomorph.localInverseAt (f i)).source)

/-- The actual local change of lifts, as a locally constant zero-cochain component. -/
def deckGaugeComponent (a : Fin 1 → ι) :
    LocallyConstant ↥(∏ᶜ fun j ↦ U (a j) : Opens (_root_.TopCat.of M))
      (ULift.{0} (ZMod 2)) where
  toFun x := ULift.up (deckBit hq (e (a 0)) (f (a 0)) x)
  isLocallyConstant := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    have hx := (leOfHom (Pi.π (fun j ↦ U (a j)) 0)) x.property
    have h : ∀ᶠ y : ↥(∏ᶜ fun j ↦ U (a j) : Opens (_root_.TopCat.of M)) in nhds x,
        deckBit hq (e (a 0)) (f (a 0)) (y : M) = deckBit hq (e (a 0)) (f (a 0)) x :=
      Filter.Tendsto.eventually continuous_subtypeVal.continuousAt
        (eventually_deckBit_eq hq (e (a 0)) (f (a 0)) ⟨he _ hx, hf _ hx⟩)
    exact h.mono fun _ h ↦ congrArg ULift.up h

/-- The zero-cochain of changes of actual local sections. -/
def deckGaugeZero :
    ((cechComplexFunctor U).obj
      ((_root_.TopCat.of M).locallyConstantAddCommGrpSheaf (ULift.{0} (ZMod 2))).obj).X 0 :=
  (TauCeti.CategoryTheory.cechXIso U
      ((_root_.TopCat.of M).locallyConstantAddCommGrpSheaf (ULift.{0} (ZMod 2))).obj 0).inv
    ((Concrete.productEquiv _).symm (deckGaugeComponent hq U e he f hf))

/-- Product coordinates of the local change-of-sections zero-cochain. -/
theorem deckGaugeZero_component (a : Fin 1 → ι) :
    TopCat.cechLocallyConstantComponent U (ULift.{0} (ZMod 2)) a
        (deckGaugeZero hq U e he f hf) = deckGaugeComponent hq U e he f hf a := by
  erw [TopCat.cechLocallyConstantComponent_apply, deckGaugeZero, Iso.inv_hom_id_apply,
    Concrete.productEquiv_symm_apply_π]

/-- Changing actual local sections changes the deck cocycle by the actual gauge coboundary. -/
theorem deckCechOne_sub_eq_d_gauge :
    deckCechOne hq U f hf - deckCechOne hq U e he =
      ((cechComplexFunctor U).obj
        ((_root_.TopCat.of M).locallyConstantAddCommGrpSheaf (ULift.{0} (ZMod 2))).obj).d 0 1
          (deckGaugeZero hq U e he f hf) := by
  apply TopCat.cechLocallyConstantComponent_ext (R := ULift.{0} (ZMod 2))
  intro a
  rw [map_sub, TopCat.cechLocallyConstantComponent_d, Fin.sum_univ_two]
  apply LocallyConstant.ext
  intro x
  erw [sub_apply, add_apply]
  simp only [smul_apply, LocallyConstant.coe_comap_apply]
  erw [deckCechOne_component, deckCechOne_component,
    deckGaugeZero_component, deckGaugeZero_component]
  apply ULift.down_injective
  have hx (j : Fin 2) := (leOfHom (Pi.π (fun j ↦ U (a j)) j)) x.property
  have h := deckBit_sub_eq_gauge hq (e (a 0)) (e (a 1)) (f (a 0)) (f (a 1))
    (he _ (hx 0)) (he _ (hx 1)) (hf _ (hx 0)) (hf _ (hx 1))
  convert h using 1 <;>
    first | rfl | (simp [deckGaugeComponent, sub_eq_add_neg]; rfl)

/-- The Čech class does not depend on the actual local sections. -/
theorem deckCechClass_eq_of_localSections :
    deckCechClass hq U f hf = deckCechClass hq U e he := by
  exact class_eq_of_boundary _ (deckCechOne hq U f hf) (deckCechOne hq U e he)
    (deckCechOne_d hq U f hf) (deckCechOne_d hq U e he)
    (deckGaugeZero hq U e he f hf) (deckCechOne_sub_eq_d_gauge hq U e he f hf)

/-- Local-section independence is preserved through the same native singular comparison. -/
theorem deckSingularClass_eq_of_localSections (hU : ⋃ i, (U i : Set M) = Set.univ)
    (hcontractible : ∀ (p : ℕ) (a : Fin (p + 1) → ι),
      (TopCat.openCoverTupleIntersection U a).Nonempty →
        ContractibleSpace (TopCat.openCoverTupleIntersection U a)) :
    deckSingularClass hq U f hf hU hcontractible =
      deckSingularClass hq U e he hU hcontractible := by
  exact congrArg
    ((TopCat.cechHomologyLocallyConstantIsoSingularCohomology
      (ULift.{0} (ZMod 2)) hU hcontractible 1).hom)
    (deckCechClass_eq_of_localSections hq U e he f hf)

end ChangeLocalSections

section RefineLocalSections

variable {κ : Type} (V : κ → Opens (_root_.TopCat.of M))
  (φ : FormalCoproduct.mk _ V ⟶ FormalCoproduct.mk _ U)

include he in
/-- The refined open sets are contained in the domains of the same actual local sections. -/
theorem refinedSectionDomains (k : κ) :
    (V k : Set M) ⊆ (hq.isLocalHomeomorph.localInverseAt (e (φ.f k))).source :=
  fun _ hx ↦ he (φ.f k) ((leOfHom (φ.φ k)) hx)

/-- Refinement restricts the actual deck cocycle, rather than choosing a different character. -/
theorem cechComplexMap_deckCechOne :
    (TauCeti.CategoryTheory.cechComplexMap
      ((_root_.TopCat.of M).locallyConstantAddCommGrpSheaf (ULift.{0} (ZMod 2))).obj φ).f 1
        (deckCechOne hq U e he) =
      deckCechOne hq V (fun k ↦ e (φ.f k)) (refinedSectionDomains hq U e he V φ) := by
  apply TopCat.cechLocallyConstantComponent_ext (R := ULift.{0} (ZMod 2))
  intro a
  erw [TopCat.cechLocallyConstantComponent_cechComplexMap,
    deckCechOne_component, deckCechOne_component]
  apply LocallyConstant.ext
  intro x
  rfl

/-- The actual Čech class restricts to its class on the refinement. -/
theorem homologyMap_deckCechClass :
    HomologicalComplex.homologyMap (TauCeti.CategoryTheory.cechComplexMap
      ((_root_.TopCat.of M).locallyConstantAddCommGrpSheaf (ULift.{0} (ZMod 2))).obj φ) 1
        (deckCechClass hq U e he) =
      deckCechClass hq V (fun k ↦ e (φ.f k)) (refinedSectionDomains hq U e he V φ) := by
  exact homologyMap_cycle_eq _ _ _ (deckCechOne hq U e he)
    (deckCechOne hq V (fun k ↦ e (φ.f k)) (refinedSectionDomains hq U e he V φ))
    (deckCechOne_d hq U e he)
    (deckCechOne_d hq V (fun k ↦ e (φ.f k)) (refinedSectionDomains hq U e he V φ))
    (cechComplexMap_deckCechOne hq U e he V φ)

/-- The same native comparison sends a refined actual deck class to the original singular class. -/
theorem deckSingularClass_refine (hU : ⋃ i, (U i : Set M) = Set.univ)
    (hcontractU : ∀ (p : ℕ) (a : Fin (p + 1) → ι),
      (TopCat.openCoverTupleIntersection U a).Nonempty →
        ContractibleSpace (TopCat.openCoverTupleIntersection U a))
    (hV : ⋃ k, (V k : Set M) = Set.univ)
    (hcontractV : ∀ (p : ℕ) (a : Fin (p + 1) → κ),
      (TopCat.openCoverTupleIntersection V a).Nonempty →
        ContractibleSpace (TopCat.openCoverTupleIntersection V a)) :
    deckSingularClass hq V (fun k ↦ e (φ.f k)) (refinedSectionDomains hq U e he V φ)
        hV hcontractV = deckSingularClass hq U e he hU hcontractU := by
  have h := ConcreteCategory.congr_hom
    (TopCat.homologyMap_cechComplexMap_comp_cechHomologyLocallyConstantIsoSingularCohomology_hom
      (ULift.{0} (ZMod 2)) φ hU hcontractU hV hcontractV 1) (deckCechClass hq U e he)
  simp only [ConcreteCategory.comp_apply] at h
  erw [homologyMap_deckCechClass] at h
  simpa only [deckSingularClass] using h

end RefineLocalSections

end CechDeckCocycle

section SmoothCoefficientDiagram

open CategoryTheory.Limits

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  (M : Type) [TopologicalSpace M] [ChartedSpace HM M]

/-- The constant mod-two coefficient sequence on the same base manifold. -/
abbrev constantModTwoSequence : ShortComplex (TopCat.Sheaf AddCommGrpCat (TopCat.of M)) :=
  ((zmodCoefficientSequence.{0} 2).map (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0})).map
    (constantSheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{0})

/-- The coefficient diagram with the smooth exponential sequence. Its three components are
the integral coefficient identification, the constant half-integer inclusion and the sign. -/
@[expose] def constantModTwoToSmoothCircleExponential :
    constantModTwoSequence M ⟶ smoothSheafAddCommGroup.circleExponentialShortComplex IM M 1 :=
  (constantSheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{0}).mapShortComplex.map
      halfCoefficientMap ≫
    smoothSheafAddCommGroup.constantAddCircleToExponential IM M 1 ≫
      (smoothSheafAddCommGroup.exponentialShortComplexIsoCircle IM M 1).hom

/-- The constant mod-two coefficient sequence is short exact. -/
theorem constantModTwoSequence_shortExact : (constantModTwoSequence M).ShortExact :=
  ((zmodCoefficientSequence_shortExact 2).map_of_exact
    (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0})).map_of_exact
      (constantSheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{0})

variable (C : SmoothGoodCover IM (M := M))

/-- Multiplication by two and reduction modulo two remain short exact on a good cover. -/
theorem shortExact_cechComplex_constantModTwoSequence :
    (((constantModTwoSequence M).map (sheafToPresheaf _ _)).map
      (cechComplexFunctor (C := Opens (TopCat.of M)) C.openSet)).ShortExact := by
  have hS := constantModTwoSequence_shortExact M
  have hZ := (zmodCoefficientSequence_shortExact 2).map_of_exact
    (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0})
  have hg : Function.Surjective
      ((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).map
        (zmodCoefficientSequence.{0} 2).g) :=
    (AddCommGrpCat.epi_iff_surjective _).mp hZ.epi_g
  exact CategoryTheory.shortExact_map_cechComplexFunctor _ _ fun _ i ↦
    Sheaf.shortExact_map_sheafSections_of_surjective hS _
      (C.constantSheaf_map_hom_app_pi_surjective hg i)

/-- The actual coefficient morphism of Čech cochain sequences on the chosen good cover. -/
@[expose] def cechSignCoefficientMap :
    (((constantModTwoSequence M).map (sheafToPresheaf _ _)).map
      (cechComplexFunctor (C := Opens (_root_.TopCat.of M)) C.openSet)) ⟶
    (((smoothSheafAddCommGroup.circleExponentialShortComplex IM M 1).map
      (sheafToPresheaf _ _)).map
        (cechComplexFunctor (C := Opens (_root_.TopCat.of M)) C.openSet)) :=
  (cechComplexFunctor (C := Opens (_root_.TopCat.of M)) C.openSet).mapShortComplex.map
    ((sheafToPresheaf _ _).mapShortComplex.map
      (constantModTwoToSmoothCircleExponential IM M))

/-- The actual sign coefficient morphism commutes with the connecting maps. -/
theorem δ_cechComplex_constantModTwoToSmoothCircleExponential (n : ℕ) :
    HomologicalComplex.homologyMap (cechSignCoefficientMap IM M C).τ₃ n ≫
        (C.shortExact_cechComplex_circleExponentialShortComplex 1).δ n (n + 1) rfl =
      (shortExact_cechComplex_constantModTwoSequence IM M C).δ n (n + 1) rfl ≫
        HomologicalComplex.homologyMap (cechSignCoefficientMap IM M C).τ₁ (n + 1) :=
  (HomologicalComplex.HomologySequence.δ_naturality (cechSignCoefficientMap IM M C)
    (shortExact_cechComplex_constantModTwoSequence IM M C)
    (C.shortExact_cechComplex_circleExponentialShortComplex 1) n (n + 1) rfl).symm

end SmoothCoefficientDiagram

section SmoothGoodCoverClass

open CategoryTheory.Limits

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  {M E : Type} [TopologicalSpace M] [TopologicalSpace E] [ChartedSpace HM M]
  [MulAction ℤˣ E] {q : E → M} (hq : IsQuotientCoveringMap q ℤˣ)

/-- Actual marked local sections give a singular class through the native comparison. -/
@[expose] def goodCoverDeckClass (C : SmoothGoodCover IM (M := M)) (e : C.Index → E)
    (he : ∀ a, (C.openSet a : Set M) ⊆
      (hq.isLocalHomeomorph.localInverseAt (e a)).source) :
    (_root_.TopCat.of M).singularCohomology (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ (ULift.{0} (ZMod 2))) 1 :=
  deckSingularClass hq C.openSet e he C.iUnion_openSet
    (fun _ a ↦ C.contractibleSpace_openCoverTupleIntersection a)

variable [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M] [IM.Boundaryless]

/-- The marked singular class is independent of both local sections and smooth good cover. -/
theorem goodCoverDeckClass_eq (C C' : SmoothGoodCover IM (M := M))
    (e : C.Index → E) (he : ∀ a, (C.openSet a : Set M) ⊆
      (hq.isLocalHomeomorph.localInverseAt (e a)).source)
    (f : C'.Index → E) (hf : ∀ a, (C'.openSet a : Set M) ⊆
      (hq.isLocalHomeomorph.localInverseAt (f a)).source) :
    goodCoverDeckClass IM hq C e he = goodCoverDeckClass IM hq C' f hf := by
  choose c hc using C.covers
  choose c' hc' using C'.covers
  obtain ⟨D, hD⟩ := exists_smoothGoodCover_refining (I := IM)
    (fun p : C.Index × C'.Index ↦ C.openSet p.1 ⊓ C'.openSet p.2)
    fun x ↦ ⟨(c x, c' x), hc x, hc' x⟩
  choose p hp using hD
  let φ : FormalCoproduct.mk _ D.openSet ⟶ FormalCoproduct.mk _ C.openSet :=
    ⟨fun d ↦ (p d).1, fun d ↦ homOfLE ((hp d).trans inf_le_left)⟩
  let φ' : FormalCoproduct.mk _ D.openSet ⟶ FormalCoproduct.mk _ C'.openSet :=
    ⟨fun d ↦ (p d).2, fun d ↦ homOfLE ((hp d).trans inf_le_right)⟩
  have h₁ := deckSingularClass_refine hq C.openSet e he D.openSet φ C.iUnion_openSet
    (fun _ a ↦ C.contractibleSpace_openCoverTupleIntersection a) D.iUnion_openSet
    (fun _ a ↦ D.contractibleSpace_openCoverTupleIntersection a)
  have h₂ := deckSingularClass_refine hq C'.openSet f hf D.openSet φ' C'.iUnion_openSet
    (fun _ a ↦ C'.contractibleSpace_openCoverTupleIntersection a) D.iUnion_openSet
    (fun _ a ↦ D.contractibleSpace_openCoverTupleIntersection a)
  have h₀ := deckSingularClass_eq_of_localSections hq D.openSet
    (fun d ↦ e (φ.f d)) (refinedSectionDomains hq C.openSet e he D.openSet φ)
    (fun d ↦ f (φ'.f d)) (refinedSectionDomains hq C'.openSet f hf D.openSet φ')
    D.iUnion_openSet (fun _ a ↦ D.contractibleSpace_openCoverTupleIntersection a)
  exact h₁.symm.trans (h₀.symm.trans h₂)

end SmoothGoodCoverClass

section PrincipalSignCore

open Bundle

variable {E M : Type*} [TopologicalSpace E] [TopologicalSpace M]
  [MulAction ℤˣ E] {q : E → M} (hq : IsQuotientCoveringMap q ℤˣ)

/-- The actual left transition on the circle induced by a marked local deck change. -/
@[expose]
def signTransition (e e' : E) (x : M) : Circle :=
  signCircle (hq.deckChange e e' x)

/-- Sign transitions retain the native ordered deck cocycle convention. -/
theorem signTransition_comp (e e' e'' : E) {x : M}
    (hx : x ∈ (hq.isLocalHomeomorph.localInverseAt e).source ∩
      (hq.isLocalHomeomorph.localInverseAt e').source ∩
      (hq.isLocalHomeomorph.localInverseAt e'').source) :
    signTransition hq e' e'' x * signTransition hq e e' x =
      signTransition hq e e'' x := by
  rw [signTransition, signTransition, ← map_mul, hq.deckChange_mul_deckChange hx]
  rfl

section SmoothSignTransitions

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  [ChartedSpace HM M]

/-- Actual sign transitions are smooth on the local inverse overlap: each is locally constant. -/
theorem contMDiffOn_signTransition (e e' : E) :
    ContMDiffOn IM (𝓡 1) ∞ (signTransition hq e e')
      ((hq.isLocalHomeomorph.localInverseAt e).source ∩
        (hq.isLocalHomeomorph.localInverseAt e').source) := by
  intro x hx
  have h := (hq.eventually_deckChange_eq hx).mono fun y hy ↦
    congrArg signCircle hy
  exact (contMDiffAt_const.congr_of_eventuallyEq h).contMDiffWithinAt

/-- The actual marked sign transitions give a smooth cocycle on the supplied good cover. -/
theorem signTransition_smoothGoodCoverCocycle (C : SmoothGoodCover IM (M := M))
    (e : C.Index → E)
    (he : ∀ i, (C.openSet i : Set M) ⊆
      (hq.isLocalHomeomorph.localInverseAt (e i)).source) :
    IsContMDiffGroupCocycle IM (𝓡 1) ∞ (fun i ↦ (C.openSet i : Set M))
      (fun i j ↦ signTransition hq (e i) (e j)) where
  mul_eq i j k _x hx := signTransition_comp hq _ _ _ ⟨⟨he i hx.1.1, he j hx.1.2⟩,
    he k hx.2⟩
  contMDiffOn i j := (contMDiffOn_signTransition hq IM (e i) (e j)).mono
    (fun _ hx ↦ ⟨he i hx.1, he j hx.2⟩)

/-- A locally constant mod-two section becomes its actual smooth sign-valued section. -/
@[expose] def smoothSignOfLocallyConstant (U : Opens (_root_.TopCat.of M)) :
    LocallyConstant U (ULift.{0} (ZMod 2)) →+ Additive C^∞⟮IM, U; 𝓡 1, Circle⟯ where
  toFun a := Additive.ofMul ⟨fun x ↦ ZMod.toCircle (a x).down,
    (a.isLocallyConstant.comp (fun z ↦ ZMod.toCircle z.down)).contMDiff⟩
  map_zero' := by
    apply Additive.toMul.injective
    apply ContMDiffMap.ext
    intro _x
    exact ZMod.toCircle.map_zero_eq_one
  map_add' a b := by
    apply Additive.toMul.injective
    apply ContMDiffMap.ext
    intro x
    exact ZMod.toCircle.map_add_eq_mul (a x).down (b x).down

end SmoothSignTransitions

section SmoothSignSheaf

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  (M : Type) [TopologicalSpace M] [ChartedSpace HM M]

/-- The pointwise sign map is an actual sheaf morphism on the same manifold. -/
@[expose] def locallyConstantToSmoothSign :
    (_root_.TopCat.of M).locallyConstantAddCommGrpSheaf (ULift.{0} (ZMod 2)) ⟶
      smoothSheafCircle IM M where
  hom :=
    { app U := AddCommGrpCat.ofHom (smoothSignOfLocallyConstant IM U.unop)
      naturality := by intro U V i; ext a; apply Additive.toMul.injective; rfl }

end SmoothSignSheaf

/-- The principal circle core is glued from the actual marked sign transitions. -/
@[expose]
def principalSignCore : FiberBundleCore E M Circle :=
  fiberBundleCoreOfGroupCocycle
    (fun e ↦ (hq.isLocalHomeomorph.localInverseAt e).source) (signTransition hq)
    (fun _ _ _ _ hx ↦ signTransition_comp hq _ _ _ hx) Circle
    (fun e ↦ (hq.isLocalHomeomorph.localInverseAt e).open_source)
    (Function.surjInv hq.surjective)
    (hq.isLocalHomeomorph.mem_localInverseAt_surjInv_source hq.surjective)
    (fun e e' ↦ (hq.continuousOn_comp_deckChange signCircle e e').congr
      (fun _ _ ↦ rfl))

/-- Each sign-core chart has the actual local inverse domain as base. -/
@[simp]
theorem principalSignCore_baseSet (e : E) :
    (principalSignCore hq).baseSet e = (hq.isLocalHomeomorph.localInverseAt e).source := by
  rw [principalSignCore, fiberBundleCoreOfGroupCocycle_baseSet]

/-- The actual sign-core transition acts by left multiplication. -/
theorem principalSignCore_coordChange (e e' : E) (x : M) (v : Circle) :
    (principalSignCore hq).coordChange e e' x v = signTransition hq e e' x • v := by
  rw [principalSignCore, fiberBundleCoreOfGroupCocycle_coordChange]

/-- Right multiplication acts on each actual glued circle fiber. -/
instance principalSignCoreMulAction (b : M) :
    MulAction Circleᵐᵒᵖ ((principalSignCore hq).Fiber b) :=
  (principalSignCore hq).mulActionFiber Circleᵐᵒᵖ b

/-- Right multiplication uses the opposite circle action, as required for a principal bundle. -/
instance principalBundle_principalSignCore :
    PrincipalBundle Circle (principalSignCore hq).Fiber := by
  unfold principalSignCore
  infer_instance

/-- The circle-core transition and the native sign-character line act by the same scalar. -/
theorem signTransition_characterCore (e e' : E) (x : M) (v : ℂ) :
    (signTransition hq e e' x : ℂ) * v =
      (hq.characterCore signCharacter).coordChange e e' x v := by
  rw [IsQuotientCoveringMap.characterCore_coordChange_apply, signTransition,
    coe_signCircle_eq_signCharacter]

/-- The preferred principal chart is the chart through the chosen actual lift. -/
theorem principalSignCore_trivializationAt (x : M) :
    trivializationAt Circle (principalSignCore hq).Fiber x =
      (principalSignCore hq).localTriv (Function.surjInv hq.surjective x) := by
  rw [principalSignCore, trivializationAt_fiberBundleCoreOfGroupCocycle]

/-- The actual associated complex-line core has the native character-line transition. -/
theorem associatedSignLine_coordChange (i j : M) {x : M}
    (hx : x ∈ (hq.isLocalHomeomorph.localInverseAt
        (Function.surjInv hq.surjective i)).source ∩
      (hq.isLocalHomeomorph.localInverseAt (Function.surjInv hq.surjective j)).source)
    (v : ℂ) :
    (associatedBundleCore Circle (principalSignCore hq).Fiber ℂ).coordChange i j x v =
      (hq.characterCore signCharacter).coordChange (Function.surjInv hq.surjective i)
        (Function.surjInv hq.surjective j) x v := by
  have hx' : x ∈ (principalSignCore hq).baseSet (Function.surjInv hq.surjective i) ∩
      (principalSignCore hq).baseSet (Function.surjInv hq.surjective j) := by
    simpa only [principalSignCore_baseSet] using hx
  rw [associatedBundleCore_coordChange, principalSignCore_trivializationAt,
    principalSignCore_trivializationAt,
    FiberBundleCore.localTriv_coordChange (principalSignCore hq) hx',
    principalSignCore_coordChange]
  change (signTransition hq (Function.surjInv hq.surjective i)
    (Function.surjInv hq.surjective j) x • (1 : Circle)) • v = _
  rw [smul_eq_mul, mul_one, Circle.smul_def, smul_eq_mul, signTransition_characterCore]

/-- The actual associated and character fibers have the same continuous complex-linear model. -/
def signLineFiberEquiv (x : M) :
    AssociatedBundle Circle (principalSignCore hq).Fiber ℂ x ≃L[ℂ]
      (hq.characterCore signCharacter).Fiber x :=
  ContinuousLinearEquiv.refl ℂ ℂ

/-- The native character core retains the chosen actual lift as preferred chart. -/
theorem signCharacterCore_indexAt (x : M) :
    (hq.characterCore signCharacter).indexAt x = Function.surjInv hq.surjective x := by
  rw [IsQuotientCoveringMap.characterCore_def, IsQuotientCoveringMap.associatedCore_indexAt]

/-- Both actual line charts read the same complex coordinate over their shared domain. -/
theorem associatedSignLine_localTriv (i : M)
    (p : TotalSpace ℂ (AssociatedBundle Circle (principalSignCore hq).Fiber ℂ))
    (hp : p.proj ∈ (hq.isLocalHomeomorph.localInverseAt
      (Function.surjInv hq.surjective i)).source) :
    ((associatedBundleCore Circle (principalSignCore hq).Fiber ℂ).localTriv i p).2 =
      ((hq.characterCore signCharacter).localTriv (Function.surjInv hq.surjective i)
        ⟨p.proj, signLineFiberEquiv hq p.proj p.snd⟩).2 := by
  rw [FiberBundleCore.localTriv_apply, associatedBundleCore_indexAt,
    VectorBundleCore.localTriv_apply, signCharacterCore_indexAt]
  exact associatedSignLine_coordChange hq p.proj i
    ⟨hq.isLocalHomeomorph.mem_localInverseAt_surjInv_source hq.surjective p.proj, hp⟩ p.snd

/-- The associated sign-line chart uses the actual chosen local inverse domain. -/
theorem associatedSignLine_localTriv_baseSet (i : M) :
    ((associatedBundleCore Circle (principalSignCore hq).Fiber ℂ).localTriv i).baseSet =
      (hq.isLocalHomeomorph.localInverseAt (Function.surjInv hq.surjective i)).source := by
  rw [associatedBundleCore_localTriv_baseSet, principalSignCore_trivializationAt,
    ← FiberBundleCore.baseSet_at, principalSignCore_baseSet]

/-- The character-line chart uses the same actual local inverse domain. -/
theorem signCharacterCore_localTriv_baseSet (e : E) :
    ((hq.characterCore signCharacter).localTriv e).baseSet =
      (hq.isLocalHomeomorph.localInverseAt e).source := by
  rw [IsQuotientCoveringMap.characterCore_def,
    IsQuotientCoveringMap.associatedCore_localTriv_baseSet]

/-- Identity in the actual preferred complex coordinates is continuous on total spaces. -/
theorem continuous_signLineTotalMap :
    Continuous (fun p : TotalSpace ℂ
      (AssociatedBundle Circle (principalSignCore hq).Fiber ℂ) ↦
      (⟨p.proj, p.snd⟩ : (hq.characterCore signCharacter).TotalSpace)) := by
  apply @FiberBundle.continuous_of_forall_trivialization M _ ℂ ℂ _ _
    (AssociatedBundle Circle (principalSignCore hq).Fiber ℂ)
    (hq.characterCore signCharacter).Fiber
    (associatedBundleCore Circle (principalSignCore hq).Fiber ℂ).toTopologicalSpace
    (hq.characterCore signCharacter).toTopologicalSpace _ (fun _ ↦ rfl)
  intro p
  let a := (associatedBundleCore Circle (principalSignCore hq).Fiber ℂ).localTriv p.proj
  let b := (hq.characterCore signCharacter).localTriv (Function.surjInv hq.surjective p.proj)
  have ha : p.proj ∈ a.baseSet := by
    rw [associatedSignLine_localTriv_baseSet]
    exact hq.isLocalHomeomorph.mem_localInverseAt_surjInv_source hq.surjective p.proj
  have hb : p.proj ∈ b.baseSet := by
    rw [signCharacterCore_localTriv_baseSet]
    exact hq.isLocalHomeomorph.mem_localInverseAt_surjInv_source hq.surjective p.proj
  refine ⟨a, b, fun _ v ↦ v, ha, hb,
    continuous_snd.continuousAt.comp (a.continuousAt (a.mem_source.2 ha)), ?_⟩
  intro q hq₁ _
  rw [associatedSignLine_localTriv_baseSet] at hq₁
  exact (associatedSignLine_localTriv hq p.proj q hq₁).symm

/-- The inverse identity in the same preferred complex coordinates is also continuous. -/
theorem continuous_signLineTotalMap_symm :
    Continuous (fun p : (hq.characterCore signCharacter).TotalSpace ↦
      (⟨p.proj, p.snd⟩ : TotalSpace ℂ
        (AssociatedBundle Circle (principalSignCore hq).Fiber ℂ))) := by
  apply @FiberBundle.continuous_of_forall_trivialization M _ ℂ ℂ _ _
    (hq.characterCore signCharacter).Fiber
    (AssociatedBundle Circle (principalSignCore hq).Fiber ℂ)
    (hq.characterCore signCharacter).toTopologicalSpace
    (associatedBundleCore Circle (principalSignCore hq).Fiber ℂ).toTopologicalSpace
    _ (fun _ ↦ rfl)
  intro p
  let a := (hq.characterCore signCharacter).localTriv (Function.surjInv hq.surjective p.proj)
  let b := (associatedBundleCore Circle (principalSignCore hq).Fiber ℂ).localTriv p.proj
  have ha : p.proj ∈ a.baseSet := by
    rw [signCharacterCore_localTriv_baseSet]
    exact hq.isLocalHomeomorph.mem_localInverseAt_surjInv_source hq.surjective p.proj
  have hb : p.proj ∈ b.baseSet := by
    rw [associatedSignLine_localTriv_baseSet]
    exact hq.isLocalHomeomorph.mem_localInverseAt_surjInv_source hq.surjective p.proj
  refine ⟨a, b, fun _ v ↦ v, ha, hb,
    continuous_snd.continuousAt.comp (a.continuousAt (a.mem_source.2 ha)), ?_⟩
  intro q _ hq₂
  rw [associatedSignLine_localTriv_baseSet] at hq₂
  exact associatedSignLine_localTriv hq p.proj ⟨q.proj, q.snd⟩ hq₂

/-- The actual associated sign line is homeomorphic over the same base to the native line. -/
def signLineTotalHomeomorph :
    TotalSpace ℂ (AssociatedBundle Circle (principalSignCore hq).Fiber ℂ) ≃ₜ
      (hq.characterCore signCharacter).TotalSpace where
  toFun p := ⟨p.proj, p.snd⟩
  invFun p := ⟨p.proj, p.snd⟩
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl
  continuous_toFun := continuous_signLineTotalMap hq
  continuous_invFun := continuous_signLineTotalMap_symm hq

/-- The total-space homeomorphism covers the identity of the actual base. -/
@[simp]
theorem signLineTotalHomeomorph_proj
    (p : TotalSpace ℂ (AssociatedBundle Circle (principalSignCore hq).Fiber ℂ)) :
    (signLineTotalHomeomorph hq p).proj = p.proj := by rfl

/-- On each actual fiber, the total-space map is the continuous complex-linear equivalence. -/
theorem signLineTotalHomeomorph_fiber (x : M)
    (v : AssociatedBundle Circle (principalSignCore hq).Fiber ℂ x) :
    signLineTotalHomeomorph hq ⟨x, v⟩ = ⟨x, signLineFiberEquiv hq x v⟩ := by rfl

end PrincipalSignCore

attribute [local instance 2000] ModuleCat.instLinear

/-- The universal transition sign acts trivially on every native mod-two Bockstein image. -/
theorem universalSign_singularBockstein (X : _root_.TopCat.{0})
    (R : ModuleCat.{0} ℤ) [Projective R] (n : ℕ)
    (a : X.singularCohomology R ℤ (ModuleCat.of ℤ (ULift.{0} (ZMod 2))) n) :
    (circleBundleTransitionSign : ℤ) • X.singularCohomologyBockstein R ℤ
      (zmodCoefficientSequence_shortExact 2) n (n + 1) rfl a =
      X.singularCohomologyBockstein R ℤ (zmodCoefficientSequence_shortExact 2)
        n (n + 1) rfl a :=
  unit_zsmul_eq_of_two_zsmul_eq_zero _ (TopCat.two_smul_singularBockstein X R n a)
    circleBundleTransitionSign


end SignLine

end TauCeti
