/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Chevalley.Reductive
public import TauCeti.Algebra.Lie.Chevalley.Semisimple
public import TauCeti.Algebra.Lie.Chevalley.SignComparison
public import TauCeti.Algebra.Lie.BaseChange.Hom

import TauCeti.LinearAlgebra.RootSystem.BaseChange.CorootSpan
import TauCeti.LinearAlgebra.Basis.RangeSpan
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Algebra.Module.Torsion.Prod
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Realization of a full Chevalley frame

A normalized Chevalley system in a split Killing Lie algebra realizes the derived part of the
full scalar-extended Chevalley Lie algebra. The center is retained as a separate factor. The
integral comparison uses the whole cocharacter lattice inside this product, so the integral
toral coordinates can mix the center and the Cartan subalgebra of the derived factor.

The normalization of the derived frame is that of `IsChevalleySystem` and its realization
`IsChevalleySystem.toAmbientLieHom`.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §§8 and 25.
* J. C. Jantzen, *Representations of Algebraic Groups*, Part II, Chapter 1.
-/

public section

open LieAlgebra LieAlgebra.IsKilling LieModule Module Set
open RootPairing.ChevalleyLieAlgebra
open scoped TensorProduct

namespace RootPairing.ChevalleyLieAlgebra

noncomputable section

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
  {P : RootPairing ι ℤ X Y} (c : P.ChevalleyConstants)
  {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
  (E : K ⊗[ℤ] RootPairing.ChevalleyLieAlgebra c ≃ₗ⁅K⁆ L)

/-- The map from the integral Chevalley algebra into its scalar-extended realization. -/
def frameHom : RootPairing.ChevalleyLieAlgebra c →ₗ⁅ℤ⁆ L where
  toLinearMap := (E.toLinearEquiv.toLinearMap.restrictScalars ℤ).comp
    (TensorProduct.mk ℤ K _ 1)
  map_lie' {z w} := by
    -- Expose the tensor generators beneath the restriction of scalars.
    change E (1 ⊗ₜ[ℤ] ⁅z, w⁆) =
      ⁅E (1 ⊗ₜ[ℤ] z), E (1 ⊗ₜ[ℤ] w)⁆
    rw [← LieEquiv.map_lie, LieAlgebra.ExtendScalars.bracket_tmul, one_mul]

/-- The integral map embeds the element with scalar coefficient one. -/
theorem frameHom_apply (z : RootPairing.ChevalleyLieAlgebra c) :
    frameHom c E z = E (1 ⊗ₜ[ℤ] z) := (rfl)

/-- The image of the full cocharacter lattice and integral root lines in a scalar-extended
realization. In characteristic zero the integral comparison is injective. -/
def frameLattice : LieSubalgebra ℤ L :=
  (frameHom c E).range

/-- The rational frame basis consists of the full toral basis and the normalized root
vectors in the chosen realization. -/
def rationalFrameBasis {J : Type*} (bY : Basis J ℤ Y) : Basis (J ⊕ ι) K L :=
  ((basis c bY).baseChange K).map E.toLinearEquiv

/-- Each rational basis vector is the image of the corresponding integral basis vector. -/
@[simp] theorem rationalFrameBasis_apply {J : Type*} (bY : Basis J ℤ Y) (i : J ⊕ ι) :
    rationalFrameBasis c E bY i = E (1 ⊗ₜ[ℤ] basis c bY i) := by simp [rationalFrameBasis]

/-- The lattice is the integral span of the full toral basis and normalized root vectors in
the realization. -/
theorem frameLattice_toSubmodule_eq_span {J : Type*} (bY : Basis J ℤ Y) :
    (frameLattice c E).toSubmodule = Submodule.span ℤ (range (rationalFrameBasis c E bY)) := by
  -- The range submodule of the integral map is the image of the span of the source basis.
  change (frameHom c E).toLinearMap.range = _
  rw [LinearMap.range_eq_map, ← (basis c bY).span_eq, Submodule.map_span, ← Set.range_comp]
  simp only [Function.comp_def, LieHom.coe_toLinearMap, frameHom_apply]
  rw [funext (rationalFrameBasis_apply c E bY)]

/-- A vector lies in the lattice exactly when all its full frame coordinates are integral. -/
theorem mem_frameLattice_iff {J : Type*} (bY : Basis J ℤ Y) (z : L) :
    z ∈ frameLattice c E ↔ ∀ i, (rationalFrameBasis c E bY).repr z i ∈ range (algebraMap ℤ K) := by
  rw [← LieSubalgebra.mem_toSubmodule, frameLattice_toSubmodule_eq_span c E bY]
  exact (rationalFrameBasis c E bY).mem_span_range_iff_forall_repr_mem z

variable [CharZero K]

/-- The integral frame embeds in its characteristic-zero realization. -/
theorem frameHom_injective :
    Function.Injective (frameHom c E) := by
  let p := P.toLinearMap.flip.toPerfPair
  let : Module.IsTorsionFree ℤ Y := p.injective.moduleIsTorsionFree p p.map_smul
  let q := equivProd c
  let : Module.IsTorsionFree ℤ (RootPairing.ChevalleyLieAlgebra c) :=
    q.injective.moduleIsTorsionFree q q.map_smul
  have h := Module.Flat.tensorProduct_mk_injective
    (R := ℤ) (S := K) (M := RootPairing.ChevalleyLieAlgebra c)
  intro z w hw
  apply h
  apply E.injective
  simpa only [frameHom_apply c E, TensorProduct.mk_apply,
    LieEquiv.coe_toLieHom] using hw

/-- The full integral frame is isomorphic over the integers to the lattice in the rational
realization. Its inverse takes values in the original full cocharacter lattice. -/
def frameLatticeEquiv :
    RootPairing.ChevalleyLieAlgebra c ≃ₗ⁅ℤ⁆ frameLattice c E :=
  LieEquiv.ofInjective _ (frameHom_injective c E)

/-- The integral comparison is the restriction of the scalar-extended comparison. -/
theorem coe_frameLatticeEquiv_apply (z : RootPairing.ChevalleyLieAlgebra c) :
    (frameLatticeEquiv c E z : L) =
      E (1 ⊗ₜ[ℤ] z) :=
  (LieEquiv.ofInjective_apply _ (frameHom_injective c E) z).trans
    (frameHom_apply c E z)

/-- The integral realization has a basis indexed by the full toral basis and the roots. -/
def frameBasis {J : Type*} (bY : Basis J ℤ Y) : Basis (J ⊕ ι) ℤ
    (frameLattice c E) :=
  (basis c bY).map (frameLatticeEquiv c E).toLinearEquiv

/-- The inverse integral coordinates are the coordinates of the same vector in the rational
frame, viewed over the integers. -/
@[simp] theorem rationalFrameBasis_repr_coe {J : Type*} (bY : Basis J ℤ Y)
    (z : frameLattice c E) (i : J ⊕ ι) :
    (rationalFrameBasis c E bY).repr (z : L) i = ((frameBasis c E bY).repr z i : K) := by
  obtain ⟨a, rfl⟩ := (frameLatticeEquiv c E).surjective z
  rw [LieEquiv.coe_toLieHom, coe_frameLatticeEquiv_apply]
  have hE : E.toLinearEquiv.symm (E (1 ⊗ₜ[ℤ] a)) = 1 ⊗ₜ[ℤ] a :=
    E.toLinearEquiv.symm_apply_apply _
  have hF : (frameLatticeEquiv c E).toLinearEquiv.symm (frameLatticeEquiv c E a) = a :=
    (frameLatticeEquiv c E).toLinearEquiv.symm_apply_apply _
  simp [rationalFrameBasis, frameBasis, hE, hF]

/-- The integral toral basis vector is the image of the chosen cocharacter. -/
@[simp] theorem frameBasis_inl {J : Type*} (bY : Basis J ℤ Y) (j : J) :
    frameBasis c E bY (.inl j) =
      frameLatticeEquiv c E (cartan c (bY j)) := by simp [frameBasis]

/-- The integral root basis vector is the image of the normalized root generator. -/
@[simp] theorem frameBasis_inr {J : Type*} (bY : Basis J ℤ Y) (i : ι) :
    frameBasis c E bY (.inr i) =
      frameLatticeEquiv c E (root c i) := by simp [frameBasis]

/-- Inverse coordinates on the toral part of the integral frame. -/
@[simp] theorem frameBasis_repr_inl {J : Type*} (bY : Basis J ℤ Y)
    (z : frameLattice c E) (j : J) :
    (frameBasis c E bY).repr z (.inl j) =
      bY.repr (equivProd c ((frameLatticeEquiv c E).symm z)).1 j := by
  simp [frameBasis]
  rfl

/-- Inverse coordinates on the root part of the integral frame. -/
@[simp] theorem frameBasis_repr_inr {J : Type*} (bY : Basis J ℤ Y)
    (z : frameLattice c E) (i : ι) :
    (frameBasis c E bY).repr z (.inr i) =
      (equivProd c ((frameLatticeEquiv c E).symm z)).2 i := by
  simp [frameBasis]
  rfl

/-- Prescribed simple-root signs specify the comparison with any table of constants on
the same datum. The forward and inverse maps fix the cocharacters and use the same root signs. -/
theorem exists_frameLatticeEquiv (c' : P.ChevalleyConstants) (b : P.Base)
    (ε : b.support → ℤˣ) :
    ∃ (s : ι → ℤˣ) (f : RootPairing.ChevalleyLieAlgebra c' ≃ₗ⁅ℤ⁆ frameLattice c E),
      (∀ i : b.support, s i = ε i) ∧ (∀ i, s (P.reflectionPerm i i) = s i) ∧
      (∀ y, (f (cartan c' y) : L) = E (1 ⊗ₜ[ℤ] cartan c y)) ∧
      (∀ i, (f (root c' i) : L) = (s i : ℤ) • E (1 ⊗ₜ[ℤ] root c i)) ∧
      (∀ y, f.symm (frameLatticeEquiv c E (cartan c y)) = cartan c' y) ∧
      ∀ i, f.symm (frameLatticeEquiv c E (root c i)) = (s i : ℤ) • root c' i := by
  obtain ⟨s, ⟨hε, hs, rfl⟩, _⟩ := c'.existsUnique_eq_twist c b ε
  let g := (twistLieEquiv c' s hs).symm
  refine ⟨s, g.trans (frameLatticeEquiv _ E), hε, hs, ?_, ?_, ?_, ?_⟩
  · intro y
    simp [g, coe_frameLatticeEquiv_apply]
  · intro i
    simp [g, coe_frameLatticeEquiv_apply]
  · intro y
    simp [g]
  · intro i
    simp [g]

end

end RootPairing.ChevalleyLieAlgebra

namespace TauCeti.IsChevalleySystem

noncomputable section

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [LieAlgebra.IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  {ω : L ≃ₗ⁅K⁆ L} {x : Weight K H L → L} (hx : IsChevalleySystem ω x)
  {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
  (P : RootPairing ι ℤ X Y) (e : ι ≃ H.root)
  (he : ∀ i j, (rootSystem H).pairingIn ℤ (e i) (e j) = P.pairing i j)
  (b : (rootSystem H).Base)

/-- The toral map to the splitting Cartan, specified by evaluation against the simple roots.
For a pairing-preserving root bijection, its kernel is the common kernel of all roots. -/
def _root_.RootPairing.cartanProjection : K ⊗[ℤ] Y →ₗ[K] H :=
  (Module.evalEquiv K H).symm.toLinearMap.comp <|
    (b.toWeightBasis.constr K).toLinearMap.comp
      (LinearMap.pi fun i : b.support ↦ (P.root' (e.symm i)).baseChange K)

omit [Finite ι] in
private theorem weight_cartanProjection_simple (i : b.support) (y : K ⊗[ℤ] Y) :
    (i : Weight K H L) (P.cartanProjection e b y) = (P.root' (e.symm i)).baseChange K y := by
  have h := b.toWeightBasis.constr_basis K
    ((LinearMap.pi fun i : b.support ↦ (P.root' (e.symm i)).baseChange K) y) i
  simpa only [RootPairing.cartanProjection, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.pi_apply, ← Weight.toLinear_apply, Module.apply_evalEquiv_symm_apply,
    RootPairing.Base.toWeightBasis_apply, rootSystem_root_apply] using h

omit [Finite ι] in
include he in
/-- A coroot is sent to the corresponding coroot of the splitting Lie algebra. -/
@[simp] theorem _root_.RootPairing.cartanProjection_tmul_coroot (j : ι) :
    P.cartanProjection e b (1 ⊗ₜ[ℤ] P.coroot j) = (rootSystem H).coroot (e j) := by
  apply (Module.evalEquiv K H).injective
  apply b.toWeightBasis.ext
  intro i
  simp only [Module.evalEquiv_apply, Module.Dual.eval_apply, RootPairing.Base.toWeightBasis_apply,
    rootSystem_root_apply, Weight.toLinear_apply, weight_cartanProjection_simple,
    rootSystem_coroot_apply]
  calc
    _ = (P.pairing (e.symm i) j : K) := by simp [RootPairing.root_coroot_eq_pairing]
    _ = _ := by
      simpa only [Equiv.apply_symm_apply] using (coe_root_coroot_eq_pairing e he (e.symm i) j).symm

omit [Finite ι] in
include he in
/-- All root evaluations agree under the toral map, including the nonsimple roots. -/
@[simp] theorem _root_.RootPairing.weight_cartanProjection (i : ι) (y : K ⊗[ℤ] Y) :
    (e i : Weight K H L) (P.cartanProjection e b y) = (P.root' i).baseChange K y := by
  let : Finite ι := Finite.of_equiv H.root e.symm
  let f := (e i : Weight K H L).toLinear.comp (P.cartanProjection e b) - (P.root' i).baseChange K
  have h := P.isCompl_span_coroot_iInf_ker_baseChange K
  obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.mp
    (h.sup_eq_top ▸ Submodule.mem_top (x := y))
  have ha' : f a = 0 := by
    have hspan : Submodule.span K (range fun j ↦ (1 : K) ⊗ₜ[ℤ] P.coroot j) ≤
        LinearMap.ker f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      simp [f, P.cartanProjection_tmul_coroot e he b, coe_root_coroot_eq_pairing e he,
        RootPairing.root_coroot_eq_pairing]
    exact hspan ha
  have hz' : ∀ j : ι, (P.root' j).baseChange K z = 0 := by
    simpa only [Submodule.mem_iInf, LinearMap.mem_ker] using hz
  have hγz : P.cartanProjection e b z = 0 := by
    apply (Module.evalEquiv K H).injective
    apply b.toWeightBasis.ext
    intro j
    simpa [weight_cartanProjection_simple] using hz' (e.symm j)
  have hz'' : f z = 0 := by simp [f, hγz, hz']
  simpa [f, sub_eq_zero] using (show f (a + z) = 0 by simp [ha', hz''])

local notation "C" => hx.chevalleyConstants P e he
local notation "A" => K ⊗[ℤ] RootPairing.ChevalleyLieAlgebra C

private def cartanProjectionIntegral : Y →ₗ[ℤ] H :=
  ((P.cartanProjection e b).restrictScalars ℤ).comp (TensorProduct.mk ℤ K Y 1)

omit [Finite ι] in
private theorem cartanProjectionIntegral_apply (y : Y) :
    cartanProjectionIntegral P e b y = P.cartanProjection e b (1 ⊗ₜ[ℤ] y) := rfl

/-- The scalar-extended map to the normalized semisimple frame. -/
def toDerivedLieHom : A →ₗ⁅K⁆ L :=
  (hx.toAmbientLieHom P e he (cartanProjectionIntegral P e b) (fun y i ↦ by
    rw [cartanProjectionIntegral_apply, P.weight_cartanProjection e he b i]
    simp)).liftBaseChange K

/-- The normalized root vector is the image of the corresponding integral root generator. -/
@[simp] theorem toDerivedLieHom_tmul_root (a : K) (i : ι) :
    hx.toDerivedLieHom P e he b (a ⊗ₜ[ℤ] root C i) = a • x (e i) := by
  rw [toDerivedLieHom, LieHom.liftBaseChange_tmul, hx.toAmbientLieHom_root]

/-- The map on toral vectors is the projection specified by the root evaluations. -/
@[simp] theorem toDerivedLieHom_baseChange_cartan (y : K ⊗[ℤ] Y) :
    hx.toDerivedLieHom P e he b ((cartan C).baseChange K y) = P.cartanProjection e b y := by
  induction y using TensorProduct.inductionOn with
  | tmul a y =>
    rw [LinearMap.baseChange_tmul, toDerivedLieHom, LieHom.liftBaseChange_tmul,
      hx.toAmbientLieHom_cartan, cartanProjectionIntegral_apply]
    have h : a • P.cartanProjection e b (1 ⊗ₜ[ℤ] y) =
        P.cartanProjection e b (a ⊗ₜ[ℤ] y) := by
      rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    exact congrArg Subtype.val h
  | add y z hy hz => simp [hy, hz]

private theorem toDerivedLieHom_surjective : Function.Surjective (hx.toDerivedLieHom P e he b) := by
  let B := hx.toIsSl2System.rootSimpleCorootFieldBasis b
  refine LinearMap.range_eq_top.mp (top_unique ?_)
  rw [← B.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i | j, rfl⟩
  · exact ⟨1 ⊗ₜ[ℤ] root C (e.symm i), by simp [B]⟩
  · refine ⟨(cartan C).baseChange K (1 ⊗ₜ[ℤ] P.coroot (e.symm j)), ?_⟩
    rw [LieHom.coe_toLinearMap, toDerivedLieHom_baseChange_cartan,
      P.cartanProjection_tmul_coroot e he b]
    simp [B]

private theorem rootCoordinate_toDerivedLieHom (z : A) (i : ι) :
    (hx.toIsSl2System.rootSimpleCorootFieldBasis b).repr
      (hx.toDerivedLieHom P e he b z) (.inl (e i)) = (baseChangeEquiv C K z).2 i := by
  classical
  let B := hx.toIsSl2System.rootSimpleCorootFieldBasis b
  let f := (Finsupp.lapply (.inl (e i))).comp B.repr.toLinearMap
  have h : f.comp H.incl.toLinearMap = 0 := b.toCoweightBasis.ext fun j ↦ by
    simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, LieSubalgebra.coe_incl,
      RootPairing.Base.toCoweightBasis_apply, rootSystem_coroot_apply, LinearMap.zero_apply]
    -- Use the field basis vector before taking its coordinate.
    change (B.repr (coroot (j : Weight K H L) : L)) (.inl (e i)) = 0
    calc
      _ = (B.repr (B (.inr j))) (.inl (e i)) :=
        congrArg (fun v ↦ B.repr v (.inl (e i)))
          (hx.toIsSl2System.rootSimpleCorootFieldBasis_inr b j).symm
      _ = 0 := by rw [Basis.repr_self, Finsupp.single_eq_of_ne (by simp)]
  have h' : f.comp (hx.toDerivedLieHom P e he b).toLinearMap =
      (Finsupp.lapply i).comp ((LinearMap.snd K _ _).comp (baseChangeEquiv C K).toLinearMap) := by
    apply baseChange_linearMap_ext
    · intro y
      have hy := LinearMap.congr_fun h (P.cartanProjection e b (1 ⊗ₜ[ℤ] y))
      simpa only [LinearMap.comp_apply, LinearMap.zero_apply, LieHom.coe_toLinearMap,
        ← LinearMap.baseChange_tmul, toDerivedLieHom_baseChange_cartan,
        LinearEquiv.coe_toLinearMap, baseChangeEquiv_cartan, LinearMap.snd_apply,
        Finsupp.lapply_apply, Finsupp.zero_apply,
        LieSubalgebra.coe_incl] using hy
    · intro j
      simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, toDerivedLieHom_tmul_root, one_smul,
        LinearEquiv.coe_toLinearMap, baseChangeEquiv_tmul_root, LinearMap.snd_apply,
        Finsupp.lapply_apply]
      -- Unfold the coordinate map to rewrite by the basis-vector equation.
      change (B.repr (x (e j))) (.inl (e i)) = Finsupp.single j (1 : K) i
      calc
        _ = (B.repr (B (.inl (e j)))) (.inl (e i)) :=
          congrArg (fun v ↦ B.repr v (.inl (e i)))
            (hx.toIsSl2System.rootSimpleCorootFieldBasis_inl b (e j)).symm
        _ = _ := by rw [Basis.repr_self]; simp [Finsupp.single_apply]
  exact LinearMap.congr_fun h' z

/-- The projection to the normalized semisimple frame has the center as its kernel. -/
theorem ker_toDerivedLieHom :
    (hx.toDerivedLieHom P e he b).ker = center K A := by
  ext z
  constructor
  · intro hz
    have hz0 := LieHom.mem_ker.mp hz
    have hr : (baseChangeEquiv C K z).2 = 0 := by
      ext i
      simp [← hx.rootCoordinate_toDerivedLieHom P e he b z i, hz0]
    let y := (baseChangeEquiv C K z).1
    have hzy : (cartan C).baseChange K y = z := (baseChangeEquiv C K).injective <| by
      rw [baseChangeEquiv_cartan]
      exact Prod.ext rfl hr.symm
    have hy : P.cartanProjection e b y = 0 := by
      apply Subtype.val_injective
      rw [← toDerivedLieHom_baseChange_cartan hx P e he b y, hzy]
      exact hz0
    rw [← hzy, baseChange_cartan_mem_center_iff]
    intro i
    simp only [← P.weight_cartanProjection e he b, hy, map_zero]
  · intro hz
    have hi := LieHom.map_center_le_center (hx.toDerivedLieHom P e he b)
      (hx.toDerivedLieHom_surjective P e he b) (LieIdeal.mem_map hz)
    simpa only [LieHom.mem_ker, center_eq_bot, LieSubmodule.mem_bot] using hi

/-- The full scalar-extended algebra is the product of its center and the normalized semisimple
Lie algebra. The first coordinate is the projection along the derived ideal. -/
def fullFrameEquiv : A ≃ₗ⁅K⁆ center K A × L := by
  let p := (LieHom.fst K _ _).comp (centerDerivedEquiv C K).toLieHom
  let f := hx.toDerivedLieHom P e he b
  have hz (z : center K A) : f z = 0 :=
    LieHom.mem_ker.mp (by rw [hx.ker_toDerivedLieHom P e he b]; exact z.property)
  refine LieEquiv.ofBijective (p.prod f) ⟨?_, ?_⟩
  · refine (injective_iff_map_eq_zero (p.prod f).toLinearMap).mpr fun a ha ↦ ?_
    have ha₁ : p a = 0 := congrArg Prod.fst ha
    have ha₂ : f a = 0 := congrArg Prod.snd ha
    have hac : a ∈ center K A := by
      rw [← hx.ker_toDerivedLieHom P e he b]
      exact LieHom.mem_ker.mpr ha₂
    simpa [p, centerDerivedEquiv_center C K ⟨a, hac⟩] using congrArg Subtype.val ha₁
  · rintro ⟨z, l⟩
    obtain ⟨a, rfl⟩ := hx.toDerivedLieHom_surjective P e he b l
    refine ⟨(z : A) + a - (p a : A), Prod.ext ?_ ?_⟩
    · -- Project through the product to evaluate the sum in the central factor.
      change p ((z : A) + a - (p a : A)) = z
      simp [p]
    · -- Project through the product to evaluate the sum in the semisimple factor.
      change f ((z : A) + a - (p a : A)) = f a
      simp only [map_sub, map_add, hz, zero_add, sub_zero]

/-- The semisimple coordinate of the full comparison. -/
@[simp] theorem fullFrameEquiv_snd (a : A) :
    (hx.fullFrameEquiv P e he b a).2 = hx.toDerivedLieHom P e he b a := (rfl)

/-- The central coordinate of the full comparison. -/
@[simp] theorem fullFrameEquiv_fst (a : A) :
    (hx.fullFrameEquiv P e he b a).1 = (centerDerivedEquiv C K a).1 := (rfl)

/-- A root vector lies wholly in the semisimple factor of the frame. -/
@[simp] theorem fullFrameEquiv_tmul_root (a : K) (i : ι) :
    hx.fullFrameEquiv P e he b (a ⊗ₜ[ℤ] root C i) = (0, a • x (e i)) := by
  have h : (1 : K) ⊗ₜ[ℤ] root C i ∈ derivedSeries K A 1 :=
    tmul_root_mem_derivedSeries_one C K i
  have ha : a ⊗ₜ[ℤ] root C i ∈ derivedSeries K A 1 := by
    simpa [TensorProduct.smul_tmul'] using (derivedSeries K A 1).smul_mem a h
  exact Prod.ext (by simp [centerDerivedEquiv_derivedSeries C K ⟨_, ha⟩]) (by simp)

/-- A coroot lies wholly in the semisimple factor and maps to the normalized coroot. -/
@[simp] theorem fullFrameEquiv_tmul_cartan_coroot (i : ι) :
    hx.fullFrameEquiv P e he b (1 ⊗ₜ[ℤ] cartan C (P.coroot i)) =
      (0, (coroot (e i : Weight K H L) : L)) := by
  have h := tmul_cartan_coroot_mem_derivedSeries_one C K i
  refine Prod.ext (by simp [centerDerivedEquiv_derivedSeries C K ⟨_, h⟩]) ?_
  rw [fullFrameEquiv_snd, ← LinearMap.baseChange_tmul, toDerivedLieHom_baseChange_cartan,
    P.cartanProjection_tmul_coroot e he b, rootSystem_coroot_apply]

/-- The full comparison carries the signed Chevalley involution to negation on the center
and the normalizing involution on the semisimple Lie algebra. -/
theorem fullFrameEquiv_chevalleyInvolution (z : A) :
    hx.fullFrameEquiv P e he b ((chevalleyInvolution C).baseChange K z) =
      (-(hx.fullFrameEquiv P e he b z).1, ω (hx.fullFrameEquiv P e he b z).2) := by
  let E := (hx.fullFrameEquiv P e he b).toLinearEquiv.toLinearMap
  let F := ((-(LinearMap.fst K (center K A) L)).prod
    (ω.toLinearEquiv.toLinearMap.comp (LinearMap.snd K (center K A) L)))
  have h : E.comp ((chevalleyInvolution C).baseChange K).toLinearEquiv.toLinearMap =
      F.comp E := by
    apply baseChange_linearMap_ext
    · intro y
      have hy : (1 : K) ⊗ₜ[ℤ] cartan C y = (cartan C).baseChange K (1 ⊗ₜ[ℤ] y) :=
        (LinearMap.baseChange_tmul _ _ _).symm
      simp only [E, F, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LieEquiv.coe_toLinearEquiv, LieEquiv.baseChange_tmul, chevalleyInvolution_cartan,
        TensorProduct.tmul_neg, map_neg, LinearMap.prod_apply, Function.prod_apply,
        LinearMap.neg_apply, LinearMap.fst_apply, LinearMap.snd_apply]
      refine Prod.ext ?_ ?_
      · rfl
      · -- Read the second component of the negative before applying the Cartan formula.
        change -((hx.fullFrameEquiv P e he b (1 ⊗ₜ[ℤ] cartan C y)).2) =
          ω (hx.fullFrameEquiv P e he b (1 ⊗ₜ[ℤ] cartan C y)).2
        rw [hy, fullFrameEquiv_snd, toDerivedLieHom_baseChange_cartan, hx.map_cartan]
    · intro i
      simp only [E, F, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LieEquiv.coe_toLinearEquiv, LieEquiv.baseChange_tmul, chevalleyInvolution_root,
        TensorProduct.tmul_neg, map_neg, LinearMap.prod_apply, Function.prod_apply,
        LinearMap.neg_apply, LinearMap.fst_apply, LinearMap.snd_apply, fullFrameEquiv_tmul_root,
        one_smul, Prod.neg_mk, neg_zero]
      rw [hx.map_root, map_reflectionPerm_self_eq_neg e he i, LieAlgebra.IsKilling.val_neg_root]
  exact LinearMap.congr_fun h z

end

end TauCeti.IsChevalleySystem
