/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Connected.IdentityComponent
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Basic
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Map
import TauCeti.AlgebraicGeometry.AugmentationPoint.ConnectedComponent
import TauCeti.RingTheory.Idempotents.Connected.Geometric
import TauCeti.RingTheory.Idempotents.Connected.Spectrum
public import TauCeti.Topology.NoetherianSpace.ConnectedComponents
import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-!
# The identity component as a Hopf ideal

Let `H` be a commutative Hopf algebra of finite type over a field `k`.  The connected component of
the counit point is stable under multiplication: equivalently, the comultiplication of the ideal
`I` cutting out that component lies in `I ⊗ H + H ⊗ I`.  Together with the counit and antipode
results already available for this ideal, this packages the identity component as a `HopfIdeal`.
No hypothesis on the field is needed.

The counit descends to a `k`-rational point of the component `Spec (H ⧸ I)`.  A connected algebra
with a rational point is geometrically connected, so the tensor square of `H ⧸ I` has connected
spectrum.  The image there of the comultiplication of the component idempotent is an idempotent
taking the value one at the identity point, hence it is one; tensor-product right exactness
identifies the kernel of `H ⊗ H → (H ⧸ I) ⊗ (H ⧸ I)` with `I ⊗ H + H ⊗ I`.

## Main declarations

* `TauCeti.Bialgebra.connectedSpace_tensorProduct_quotient_connectedComponentIdeal`: the product
  of the connected components of the augmentation points of two bialgebras is connected.
* `TauCeti.HopfAlgebra.comul_mem_connectedComponentIdeal_augmentationPoint`: the component ideal
  is stable under comultiplication.
* `TauCeti.HopfAlgebra.identityComponentHopfIdeal`: the Hopf ideal cutting out the identity
  component.
* `TauCeti.HopfAlgebra.map_identityComponentHopfIdeal_le`: a homomorphism of affine groups maps
  the identity component into the identity component.
* `TauCeti.HopfAlgebra.identityComponentHomEquiv`: homomorphisms from a connected affine group or
  monoid to an affine group of finite type are the same as homomorphisms to its identity component.

## References

* J. S. Milne, *Algebraic Groups* (2017), Propositions 1.34 and 2.37.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Section 6.7.
-/

public section

open AlgebraicGeometry
open scoped TensorProduct

namespace TauCeti.Bialgebra

universe u v w

variable (k : Type u) [Field k]
variable (H : Type v) [CommRing H] [_root_.Bialgebra k H] [LocallyConnectedSpace (PrimeSpectrum H)]
variable (K : Type w) [CommRing K] [_root_.Bialgebra k K] [LocallyConnectedSpace (PrimeSpectrum K)]

/-- **The product of the connected components of the augmentation points is connected.** For
commutative bialgebras `H` and `K` over a field `k` with locally connected spectra, the tensor
product of the quotients cutting out the connected components of the two augmentation points has
connected spectrum: the component of `K` is connected and the counit is a rational point of it,
so it is geometrically connected. For Hopf algebras, the product of the identity components of two
affine groups is connected. -/
theorem connectedSpace_tensorProduct_quotient_connectedComponentIdeal :
    ConnectedSpace (PrimeSpectrum
      ((H ⧸ PrimeSpectrum.connectedComponentIdeal (augmentationPoint k H)) ⊗[k]
        (K ⧸ PrimeSpectrum.connectedComponentIdeal (augmentationPoint k K)))) :=
  have := PrimeSpectrum.connectedSpace_quotient_connectedComponentIdeal (augmentationPoint k H)
  have := PrimeSpectrum.connectedSpace_quotient_connectedComponentIdeal (augmentationPoint k K)
  connectedSpace_primeSpectrum_tensorProduct_of_forall_field fun L _ _ ↦
    connectedSpace_primeSpectrum_tensorProduct_of_algHom
      (AlgHom.kernelPointConnectedComponentAlgHom (_root_.Bialgebra.counitAlgHom k K)) L

end TauCeti.Bialgebra

namespace TauCeti.HopfAlgebra

universe u v

variable {k : Type u} [Field k]
variable {H : Type v} [CommRing H] [_root_.HopfAlgebra k H] [Algebra.FiniteType k H]

omit [Algebra.FiniteType k H] in
private theorem map_tensorSquare_comul_apply
    {B : Type v} [CommRing B] [Algebra k B]
    (q : H →ₐ[k] B) (f : (B ⊗[k] B) →ₐ[k] k) (x : H) :
    f (Algebra.TensorProduct.map q q (Coalgebra.comul (R := k) x)) =
      ((WithConv.toConv
          ((f.comp (Algebra.TensorProduct.includeLeft
            (R := k) (S := k) (A := B) (B := B))).comp q)) *
        WithConv.toConv
          ((f.comp (Algebra.TensorProduct.includeRight
            (R := k) (A := B) (B := B))).comp q)).ofConv x := by
  rw [AlgHom.convMul_apply]
  induction Coalgebra.comul (R := k) x using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx, hy]
  | tmul x y =>
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lift_tmul]
      -- The convolution wrappers reduce to the two restrictions of `f` only after application.
      change f (q x ⊗ₜ[k] q y) = f (q x ⊗ₜ[k] 1) * f (1 ⊗ₜ[k] q y)
      rw [← map_mul]
      congr 1
      simp

omit [Algebra.FiniteType k H] in
private theorem map_tensorSquare_quotient_comul_connectedComponentIdempotent_eq_one
    [LocallyConnectedSpace (PrimeSpectrum H)] :
    Algebra.TensorProduct.map
        (Ideal.Quotient.mkₐ k
          (PrimeSpectrum.connectedComponentIdeal (Bialgebra.augmentationPoint k H)))
        (Ideal.Quotient.mkₐ k
          (PrimeSpectrum.connectedComponentIdeal (Bialgebra.augmentationPoint k H)))
        (Coalgebra.comul (R := k)
          (PrimeSpectrum.connectedComponentIdempotent (Bialgebra.augmentationPoint k H))) = 1 := by
  let I := PrimeSpectrum.connectedComponentIdeal (Bialgebra.augmentationPoint k H)
  let e := PrimeSpectrum.connectedComponentIdempotent (Bialgebra.augmentationPoint k H)
  let B := H ⧸ I
  let q : H →ₐ[k] B := Ideal.Quotient.mkₐ k I
  let F : (H ⊗[k] H) →ₐ[k] (B ⊗[k] B) := Algebra.TensorProduct.map q q
  -- The counit descends to a rational point of the component, which is therefore geometrically
  -- connected, so that its tensor square is connected.
  let ε : B →ₐ[k] k :=
    AlgHom.kernelPointConnectedComponentAlgHom (_root_.Bialgebra.counitAlgHom k H)
  have hconn : ConnectedSpace (PrimeSpectrum (B ⊗[k] B)) :=
    Bialgebra.connectedSpace_tensorProduct_quotient_connectedComponentIdeal k H H
  have ha_idem : IsIdempotentElem (F (Coalgebra.comul (R := k) e)) :=
    ((PrimeSpectrum.isIdempotentElem_connectedComponentIdempotent
      (Bialgebra.augmentationPoint k H)).map
        (_root_.Bialgebra.comulAlgHom k H).toRingHom).map F.toRingHom
  -- The idempotent `F (Δ e)` is zero or one; it is one at the identity point of the square.
  let f : (B ⊗[k] B) →ₐ[k] k := Algebra.TensorProduct.lift ε ε fun _ _ ↦ Commute.all _ _
  have hf : ∀ g : B →ₐ[k] B ⊗[k] B, f.comp g = ε →
      (f.comp g).comp q = (1 : WithConv (H →ₐ[k] k)).ofConv := fun g hg ↦ by
    rw [hg, Bialgebra.ofConv_one_eq_counitAlgHom]
    exact AlgHom.kernelPointConnectedComponentAlgHom_comp_mk _
  have heval : f (F (Coalgebra.comul (R := k) e)) = 1 := by
    rw [map_tensorSquare_comul_apply q f e,
      hf _ (Algebra.TensorProduct.lift_comp_includeLeft ε ε _),
      hf _ (Algebra.TensorProduct.lift_comp_includeRight' ε ε _), WithConv.toConv_ofConv, mul_one]
    exact AlgHom.map_connectedComponentIdempotent_kernelPoint_eq_one
      (_root_.Bialgebra.counitAlgHom k H)
  refine ha_idem.eq_zero_or_eq_one_of_preconnectedSpace.resolve_left fun h ↦ ?_
  rw [h, map_zero] at heval
  exact zero_ne_one heval

omit [Algebra.FiniteType k H] in
private theorem comul_one_sub_connectedComponentIdempotent_mem
    [LocallyConnectedSpace (PrimeSpectrum H)] :
    Coalgebra.comul (R := k)
        (1 - PrimeSpectrum.connectedComponentIdempotent (Bialgebra.augmentationPoint k H)) ∈
      Ideal.leftTensorIdeal (R := k) (B := H)
          (PrimeSpectrum.connectedComponentIdeal (Bialgebra.augmentationPoint k H)) ⊔
        Ideal.rightTensorIdeal (R := k) (A := H)
          (PrimeSpectrum.connectedComponentIdeal (Bialgebra.augmentationPoint k H)) := by
  let I := PrimeSpectrum.connectedComponentIdeal (Bialgebra.augmentationPoint k H)
  let e := PrimeSpectrum.connectedComponentIdempotent (Bialgebra.augmentationPoint k H)
  let B := H ⧸ I
  let q : H →ₐ[k] B := Ideal.Quotient.mkₐ k I
  let F : (H ⊗[k] H) →ₐ[k] (B ⊗[k] B) := Algebra.TensorProduct.map q q
  have hq : Function.Surjective q := Ideal.Quotient.mkₐ_surjective k I
  have ha_eq_one : F (Coalgebra.comul (R := k) e) = 1 :=
    map_tensorSquare_quotient_comul_connectedComponentIdempotent_eq_one
  have hker : Coalgebra.comul (R := k) (1 - e) ∈ RingHom.ker F.toRingHom := by
    rw [RingHom.mem_ker]
    rw [map_sub, Bialgebra.comul_one, map_sub, map_one]
    -- The ring-hom coercion of `F` blocks rewriting by the named equality until application is
    -- exposed.
    change 1 - F (Coalgebra.comul (R := k) e) = 0
    rw [ha_eq_one, sub_self]
  have hker_eq : RingHom.ker F.toRingHom =
      Ideal.leftTensorIdeal (R := k) (B := H) I ⊔
        Ideal.rightTensorIdeal (R := k) (A := H) I := by
    have hqker : RingHom.ker (q : H →+* B) = I := by
      -- Unfold the local quotient-map abbreviation for Mathlib's kernel theorem.
      change RingHom.ker (Ideal.Quotient.mkₐ k I : H →+* H ⧸ I) = I
      exact Ideal.Quotient.mkₐ_ker k I
    -- Unfold the local tensor-square map abbreviation before tensor-product exactness rewrites it.
    change RingHom.ker (Algebra.TensorProduct.map q q : H ⊗[k] H →+* B ⊗[k] B) = _
    simpa only [AlgHom.toRingHom_eq_coe, hqker] using
      AlgHom.ker_tensorProduct_map_eq_leftTensorIdeal_sup_rightTensorIdeal q q hq hq
  rwa [hker_eq] at hker

/-- The ideal cutting out the augmentation point's connected component is stable under
comultiplication. -/
theorem comul_mem_connectedComponentIdeal_augmentationPoint
    {x : H} :
    letI : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
    letI : LocallyConnectedSpace (PrimeSpectrum H) := inferInstance
    x ∈ PrimeSpectrum.connectedComponentIdeal (Bialgebra.augmentationPoint k H) →
      Coalgebra.comul (R := k) x ∈
        Ideal.leftTensorIdeal (R := k) (B := H)
            (PrimeSpectrum.connectedComponentIdeal (Bialgebra.augmentationPoint k H)) ⊔
          Ideal.rightTensorIdeal (R := k) (A := H)
            (PrimeSpectrum.connectedComponentIdeal (Bialgebra.augmentationPoint k H)) := by
  dsimp only
  let _ : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  let _ : LocallyConnectedSpace (PrimeSpectrum H) := inferInstance
  intro hx
  let z : PrimeSpectrum H := Bialgebra.augmentationPoint k H
  let I := PrimeSpectrum.connectedComponentIdeal z
  -- Expose the local component ideal so its principal-generator characterization can rewrite.
  change x ∈ I at hx
  change Coalgebra.comul (R := k) x ∈
    Ideal.leftTensorIdeal (R := k) (B := H) I ⊔
      Ideal.rightTensorIdeal (R := k) (A := H) I
  rw [PrimeSpectrum.mem_connectedComponentIdeal_iff] at hx
  obtain ⟨a, rfl⟩ := hx
  rw [Bialgebra.comul_mul]
  exact Ideal.mul_mem_left _ _
    (comul_one_sub_connectedComponentIdempotent_mem (k := k) (H := H))

/-- The Hopf ideal cutting out the connected component of the identity in a finite-type affine
group over a field. -/
noncomputable def identityComponentHopfIdeal : HopfIdeal k H := by
  letI : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  letI : LocallyConnectedSpace (PrimeSpectrum H) := inferInstance
  exact HopfIdeal.ofIdeal
      (PrimeSpectrum.connectedComponentIdeal (Bialgebra.augmentationPoint k H))
      (fun _ hx ↦ comul_mem_connectedComponentIdeal_augmentationPoint hx)
      (fun x hx ↦ by
        have hx' : x ∈ RingHom.ker
            (_root_.Bialgebra.counitAlgHom k H).toRingHom :=
          AlgHom.connectedComponentIdeal_kernelPoint_le_ker
            (_root_.Bialgebra.counitAlgHom k H) hx
        rw [← Bialgebra.counitAlgHom_apply]
        exact RingHom.mem_ker.mp hx')
      (fun _ hx ↦
        (antipode_mem_connectedComponentIdeal_augmentationPoint_iff (k := k)).mpr hx)

/-- The underlying ideal of the identity-component Hopf ideal is the ideal generated by the
complement of the augmentation point's component idempotent. -/
@[simp]
theorem identityComponentHopfIdeal_toIdeal
    : letI : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
      letI : LocallyConnectedSpace (PrimeSpectrum H) := inferInstance
      (identityComponentHopfIdeal (k := k) (H := H)).toIdeal =
        PrimeSpectrum.connectedComponentIdeal (Bialgebra.augmentationPoint k H) := by
  dsimp only
  rfl

/-- The underlying ideal of the identity-component Hopf ideal is generated by `1 - e`, for `e` the
idempotent selecting the connected component of the augmentation point. -/
theorem identityComponentHopfIdeal_toIdeal_eq_span
    : letI : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
      letI : LocallyConnectedSpace (PrimeSpectrum H) := inferInstance
      (identityComponentHopfIdeal (k := k) (H := H)).toIdeal = Ideal.span
        {1 - PrimeSpectrum.connectedComponentIdempotent (Bialgebra.augmentationPoint k H)} := by
  let _ : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  exact identityComponentHopfIdeal_toIdeal.trans (PrimeSpectrum.connectedComponentIdeal_eq_span _)

/-- Membership in the identity-component Hopf ideal is membership in the ideal cutting out the
augmentation point's connected component. -/
@[simp]
theorem mem_identityComponentHopfIdeal
    {x : H} : letI : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
      letI : LocallyConnectedSpace (PrimeSpectrum H) := inferInstance
      x ∈ identityComponentHopfIdeal (k := k) (H := H) ↔
        x ∈ PrimeSpectrum.connectedComponentIdeal (Bialgebra.augmentationPoint k H) := by
  dsimp only
  rfl

/-- The identity-component Hopf ideal of a finite-type affine group vanishes exactly when its
spectrum is connected. -/
@[simp]
theorem identityComponentHopfIdeal_eq_bot_iff_connectedSpace :
    identityComponentHopfIdeal (k := k) (H := H) = ⊥ ↔
      ConnectedSpace (PrimeSpectrum H) := by
  constructor
  · intro h
    let _ : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
    let z := Bialgebra.augmentationPoint k H
    have hbot : PrimeSpectrum.connectedComponentIdeal z = ⊥ := by
      rw [← identityComponentHopfIdeal_toIdeal, h, HopfIdeal.bot_toIdeal]
    let e := (Ideal.quotEquivOfEq hbot).trans (RingEquiv.quotientBot H)
    exact (PrimeSpectrum.homeomorphOfRingEquiv e).connectedSpace_iff.mp
      (PrimeSpectrum.connectedSpace_quotient_connectedComponentIdeal z)
  · intro h
    let _ : ConnectedSpace (PrimeSpectrum H) := h
    let _ : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
    let _ : LocallyConnectedSpace (PrimeSpectrum H) := inferInstance
    let z : PrimeSpectrum H := Bialgebra.augmentationPoint k H
    apply HopfIdeal.ext
    intro x
    rw [mem_identityComponentHopfIdeal, HopfIdeal.mem_bot]
    rw [PrimeSpectrum.mem_connectedComponentIdeal_iff (x := z)]
    simp only [PrimeSpectrum.connectedComponentIdempotent_eq_one, sub_self, mul_zero,
      exists_const]
    exact ⟨Eq.symm, Eq.symm⟩

/-- **The identity component is functorial.** A morphism `f : H → K` of commutative Hopf algebras
of finite type over a field maps the Hopf ideal of the identity component of `H` into that of
`K`. Contravariantly, a homomorphism of affine groups maps the identity component of its source
into the identity component of its target. -/
theorem apply_mem_identityComponentHopfIdeal {K : Type*} [CommRing K] [_root_.HopfAlgebra k K]
    [Algebra.FiniteType k K] (f : H →ₐc[k] K) {x : H}
    (hx : x ∈ identityComponentHopfIdeal (k := k) (H := H)) :
    f x ∈ identityComponentHopfIdeal (k := k) (H := K) := by
  let _ : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  let _ : IsNoetherianRing K := Algebra.FiniteType.isNoetherianRing k K
  rw [mem_identityComponentHopfIdeal] at hx ⊢
  rw [← f.comap_augmentationPoint] at hx
  exact PrimeSpectrum.connectedComponentIdeal_comap_le_comap _ _ hx

/-- The image of the Hopf ideal of the identity component under a morphism of commutative Hopf
algebras of finite type over a field lies in the Hopf ideal of the identity component of the
target. -/
theorem map_identityComponentHopfIdeal_le {K : Type*} [CommRing K] [_root_.HopfAlgebra k K]
    [Algebra.FiniteType k K] (f : H →ₐc[k] K) :
    (identityComponentHopfIdeal (k := k) (H := H)).map f ≤
      identityComponentHopfIdeal (k := k) (H := K) :=
  HopfIdeal.map_le_iff.mpr fun _ hx ↦ apply_mem_identityComponentHopfIdeal f hx

/-- The Hopf ideal of the identity component is killed by every morphism to a bialgebra with
connected spectrum. Contravariantly, a homomorphism from a connected affine group or monoid has
image in the identity component. -/
theorem identityComponentHopfIdeal_toIdeal_le_ker {B : Type*} [CommRing B] [_root_.Bialgebra k B]
    [ConnectedSpace (PrimeSpectrum B)] (f : H →ₐc[k] B) :
    (identityComponentHopfIdeal (k := k) (H := H)).toIdeal ≤
      RingHom.ker f.toAlgHom.toRingHom := by
  let _ : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  rw [identityComponentHopfIdeal_toIdeal, ← f.comap_augmentationPoint]
  exact PrimeSpectrum.connectedComponentIdeal_comap_le_ker _ _

variable (H) in
/-- **Homomorphisms from a connected group factor through the identity component.** For a
bialgebra `B` with connected spectrum, composition with the inclusion `G° → G` is a bijection from
the homomorphisms `Spec B → G°` to the homomorphisms `Spec B → G`. -/
noncomputable def identityComponentHomEquiv (B : Type*) [CommRing B] [_root_.Bialgebra k B]
    [ConnectedSpace (PrimeSpectrum B)] :
    (H ⧸ (identityComponentHopfIdeal (k := k) (H := H)).toIdeal →ₐc[k] B) ≃ (H →ₐc[k] B) where
  toFun f := f.comp (Bialgebra.Quotient.mkBialgHom _)
  invFun f := Bialgebra.Quotient.liftBialgHom _ f (identityComponentHopfIdeal_toIdeal_le_ker f)
  left_inv f := (Bialgebra.Quotient.liftBialgHom_unique _ _ _ f rfl).symm
  right_inv f := Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom _ f _

/-- The bijection composes a homomorphism to `G°` with the inclusion `G° → G`. -/
@[simp]
theorem identityComponentHomEquiv_apply {B : Type*} [CommRing B] [_root_.Bialgebra k B]
    [ConnectedSpace (PrimeSpectrum B)]
    (f : H ⧸ (identityComponentHopfIdeal (k := k) (H := H)).toIdeal →ₐc[k] B) :
    identityComponentHomEquiv H B f = f.comp (Bialgebra.Quotient.mkBialgHom _) :=
  (rfl)

/-- The homomorphism to `G°` attached to `f`, composed with the inclusion `G° → G`, is `f`. -/
@[simp]
theorem identityComponentHomEquiv_symm_comp_mkBialgHom {B : Type*} [CommRing B]
    [_root_.Bialgebra k B] [ConnectedSpace (PrimeSpectrum B)] (f : H →ₐc[k] B) :
    ((identityComponentHomEquiv H B).symm f).comp (Bialgebra.Quotient.mkBialgHom _) = f :=
  (identityComponentHomEquiv H B).apply_symm_apply f

/-- The homomorphism to `G°` attached to the composite of `f` with the inclusion `G° → G` is `f`. -/
@[simp]
theorem identityComponentHomEquiv_symm_comp {B : Type*} [CommRing B] [_root_.Bialgebra k B]
    [ConnectedSpace (PrimeSpectrum B)]
    (f : H ⧸ (identityComponentHopfIdeal (k := k) (H := H)).toIdeal →ₐc[k] B) :
    (identityComponentHomEquiv H B).symm (f.comp (Bialgebra.Quotient.mkBialgHom _)) = f :=
  (identityComponentHomEquiv H B).symm_apply_apply f

/-- The homomorphism to `G°` attached to `f` takes the value of `f` on quotient classes. -/
@[simp]
theorem identityComponentHomEquiv_symm_apply_mk {B : Type*} [CommRing B] [_root_.Bialgebra k B]
    [ConnectedSpace (PrimeSpectrum B)] (f : H →ₐc[k] B) (x : H) :
    (identityComponentHomEquiv H B).symm f (Ideal.Quotient.mk _ x) = f x :=
  Bialgebra.Quotient.liftBialgHom_mk _ f (identityComponentHopfIdeal_toIdeal_le_ker f) x

end TauCeti.HopfAlgebra
