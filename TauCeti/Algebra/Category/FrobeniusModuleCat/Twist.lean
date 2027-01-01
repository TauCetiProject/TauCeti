/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Subcategory
public import TauCeti.Algebra.Module.LinearMap.Iterate
public import Mathlib.LinearAlgebra.Trace

/-!
# Scalar twists of Frobenius modules

Multiplication of a linearized Frobenius by a unit preserves invertibility of its
linearization, even when the scalar endomorphism is not surjective. Twisting composes
multiplicatively and is compatible with tensor products and change of coefficients.
If the twist scalar is fixed by the coefficient Frobenius, its contribution to the
`d`-fold Frobenius is its `d`-th power. In particular a chosen square root `c` of
`q` gives the half Tate twist by `c⁻¹`, whose square is the twist by `q⁻¹`.

Twists by `b` and `b'` are isomorphic if `e b = b' σ(e)` for a unit `e`
(`TauCeti.FrobeniusModuleCat.twistIso`).

## References

* D. Xu and X. Zhu, *Bessel F-isocrystals for reductive groups*, Invent. Math. 227 (2022),
  997–1092, §4.4.3.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct ChangeOfRings

universe u

namespace TauCeti.FrobeniusModuleCat

variable {R : Type u} [CommRing R] {σ : R →+* R}

/-- Twist the linearized Frobenius by a unit `b`, leaving the module unchanged. The carrier
is exposed so that the original module's elements and linear maps can be used after twisting. -/
abbrev twist (M : FrobeniusModuleCat σ) (b : Rˣ) : FrobeniusModuleCat σ where
  carrier := M.carrier
  linearization := M.linearization ≪≫ (LinearEquiv.smulOfUnit b).toModuleIso

/-- Twisting preserves the underlying module. -/
@[simp] theorem twist_carrier (M : FrobeniusModuleCat σ) (b : Rˣ) :
    (M.twist b).carrier = M.carrier := (rfl)

/-- Twists of finite projective Frobenius modules are finite projective. -/
theorem isFiniteProjective_twist {M : FrobeniusModuleCat σ} (hM : isFiniteProjective σ M)
    (b : Rˣ) : isFiniteProjective σ (M.twist b) := by
  rwa [isFiniteProjective_iff, twist_carrier, ← isFiniteProjective_iff]

/-- The twisted Frobenius is multiplication of the original Frobenius by the twist scalar. -/
@[simp] theorem twist_frobenius (M : FrobeniusModuleCat σ) (b : Rˣ) :
    (M.twist b).frobenius = (b : R) • M.frobenius := by
  ext x
  rw [LinearMap.smul_apply, frobenius_apply (M.twist b), frobenius_apply M]
  dsimp only [twist]
  rw [Iso.trans_hom]
  refine (ModuleCat.comp_apply _ _ _).trans ?_
  rw [LinearEquiv.toModuleIso_hom]
  -- The linear equivalence `smulOfUnit` acts by the underlying scalar of `b`.
  rfl

/-- The vectors `x` fixed by the Frobenius twisted by `b⁻¹` are those with `F x = b x` for the
original Frobenius `F`. -/
theorem twist_inv_frobenius_apply_eq_self_iff (M : FrobeniusModuleCat σ) (b : Rˣ) (x : M.carrier) :
    (M.twist b⁻¹).frobenius x = x ↔ M.frobenius x = (b : R) • x := by
  rw [twist_frobenius, LinearMap.smul_apply, ← Units.smul_def, ← Units.smul_def, inv_smul_eq_iff]

/-- Twisting by the identity scalar leaves the module and its Frobenius unchanged. -/
@[simp] theorem twist_one (M : FrobeniusModuleCat σ) : M.twist 1 = M := by
  apply congrArg (FrobeniusModuleCat.mk M.carrier)
  apply Iso.ext
  -- The carrier is unchanged, so it suffices to compare the linearizations on that carrier.
  change (M.twist 1).linearization.hom = M.linearization.hom
  rw [(M.twist 1).linearization_hom_eq, M.linearization_hom_eq, twist_frobenius,
    Units.val_one, one_smul]

/-- Two successive scalar twists are the twist by the product of their scalars. -/
@[simp] theorem twist_twist (M : FrobeniusModuleCat σ) (b c : Rˣ) :
    (M.twist b).twist c = M.twist (b * c) := by
  apply congrArg (FrobeniusModuleCat.mk M.carrier)
  apply Iso.ext
  -- Compare the linearizations on their common carrier through the semilinear maps.
  change ((M.twist b).twist c).linearization.hom = (M.twist (b * c)).linearization.hom
  rw [((M.twist b).twist c).linearization_hom_eq, (M.twist (b * c)).linearization_hom_eq]
  simp only [twist_frobenius, smul_smul, Units.val_mul, mul_comm]

/-- Twisting is functorial on horizontal maps, with the original underlying linear map. -/
@[expose] def twistFunctor (b : Rˣ) : FrobeniusModuleCat σ ⥤ FrobeniusModuleCat σ where
  obj M := M.twist b
  map f := homMkOfFrobenius f.hom.f (fun x ↦ by
    simp only [twist_frobenius, LinearMap.smul_apply, map_smul]
    exact congrArg ((b : R) • ·) (map_frobenius f x))
  map_id M := hom_ext (homMkOfFrobenius_hom_f _ _)
  map_comp f g := hom_ext (by
    simp only [homMkOfFrobenius_hom_f, comp_hom_f])

/-- The twist functor acts on objects by the scalar twist. -/
@[simp] theorem twistFunctor_obj (M : FrobeniusModuleCat σ) (b : Rˣ) :
    (twistFunctor b).obj M = M.twist b := (rfl)

/-- The twist functor leaves the underlying module map unchanged. -/
@[simp] theorem twistFunctor_map_hom_f (b : Rˣ) {M N : FrobeniusModuleCat σ} (f : M ⟶ N) :
    ((twistFunctor b).map f).hom.f = f.hom.f := homMkOfFrobenius_hom_f _ _

/-- Twists by `b` and `b'` are isomorphic if `e b = b' σ(e)` for a unit `e`. The isomorphism is
multiplication by `e`. -/
def twistIso (M : FrobeniusModuleCat σ) {b b' : Rˣ} (e : Rˣ) (h : (e : R) * b = b' * σ e) :
    M.twist b ≅ M.twist b' :=
  isoMkOfFrobenius (LinearEquiv.smulOfUnit e).toModuleIso fun x ↦ by
    -- Both modules have the carrier of `M`, on which the isomorphism acts as the scalar `e`.
    change (e : R) • (M.twist b).frobenius x = (M.twist b').frobenius ((e : R) • x)
    rw [LinearMap.map_smulₛₗ, twist_frobenius, twist_frobenius, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_smul, smul_smul, h, mul_comm]

/-- The isomorphism of twists is multiplication by `e`. -/
@[simp] theorem twistIso_hom_hom_f_apply (M : FrobeniusModuleCat σ) {b b' : Rˣ} (e : Rˣ)
    (h : (e : R) * b = b' * σ e) (x : M.carrier) :
    (M.twistIso e h).hom.hom.f x = (e : R) • x :=
  congrArg (fun g : M.carrier ⟶ M.carrier ↦ g x)
    (isoMkOfFrobenius_hom_hom_f (M := M.twist b) (N := M.twist b')
      (LinearEquiv.smulOfUnit e).toModuleIso _)

/-- The inverse of the isomorphism of twists is multiplication by `e⁻¹`. -/
@[simp] theorem twistIso_inv_hom_f_apply (M : FrobeniusModuleCat σ) {b b' : Rˣ} (e : Rˣ)
    (h : (e : R) * b = b' * σ e) (x : M.carrier) :
    (M.twistIso e h).inv.hom.f x = ((e⁻¹ : Rˣ) : R) • x :=
  congrArg (fun g : M.carrier ⟶ M.carrier ↦ g x)
    (isoMkOfFrobenius_inv_hom_f (M := M.twist b) (N := M.twist b')
      (LinearEquiv.smulOfUnit e).toModuleIso _)

/-- The `d`-fold Frobenius of a scalar twist accumulates the twisted norm of the scalar. -/
theorem twist_frobenius_iterate (M : FrobeniusModuleCat σ) (b : Rˣ) (d : ℕ) (x : M.carrier) :
    (M.twist b).frobenius^[d] x =
      (σ : R →* R).twistedNorm d (b : R) • M.frobenius^[d] x := by
  exact (congrArg (fun F : M.carrier →ₛₗ[σ] M.carrier ↦ F^[d] x)
    (twist_frobenius M b)).trans (M.frobenius.iterate_smul_apply_eq_twistedNorm_smul b d x)

/-- For a fixed twist scalar the twisted norm becomes the ordinary power. -/
theorem twist_frobenius_iterate_of_fixed (M : FrobeniusModuleCat σ) (b : Rˣ)
    (hb : σ (b : R) = b) (d : ℕ) (x : M.carrier) :
    (M.twist b).frobenius^[d] x = (b : R) ^ d • M.frobenius^[d] x := by
  rw [twist_frobenius_iterate, (σ : R →* R).twistedNorm_eq_pow_of_apply_eq_self hb]

/-- When the coefficient Frobenius has period dividing `d`, twisting scales the linear
Frobenius after `d` steps by the twisted norm of the scalar. -/
theorem twist_linearIterate (M : FrobeniusModuleCat σ) (b : Rˣ)
    {d : ℕ} (hd : (σ : R → R)^[d] = id) :
    (M.twist b).frobenius.linearIterate hd =
      (σ : R →* R).twistedNorm d (b : R) • M.frobenius.linearIterate hd := by
  ext x
  simpa only [LinearMap.linearIterate_apply, LinearMap.smul_apply] using
    M.twist_frobenius_iterate b d x

/-- When the coefficient Frobenius has period dividing `d`, the linear Frobenius after
`d` steps is multiplied by the `d`-th power of a fixed twist scalar. -/
theorem twist_linearIterate_of_fixed (M : FrobeniusModuleCat σ) (b : Rˣ)
    (hb : σ (b : R) = b) {d : ℕ} (hd : (σ : R → R)^[d] = id) :
    (M.twist b).frobenius.linearIterate hd = (b : R) ^ d • M.frobenius.linearIterate hd := by
  rw [twist_linearIterate, (σ : R →* R).twistedNorm_eq_pow_of_apply_eq_self hb]

private theorem tensorProduct_map_twist_frobenius (M N : FrobeniusModuleCat σ) (b c : Rˣ) :
    TensorProduct.map (M.twist b).frobenius (N.twist c).frobenius =
      ((b * c : Rˣ) : R) • TensorProduct.map M.frobenius N.frobenius := by
  rw [twist_frobenius, twist_frobenius, TensorProduct.map_smul_left, TensorProduct.map_smul_right,
    smul_smul, Units.val_mul]

/-- A twist of each tensor factor is the twist of the tensor product by the product scalar. -/
def tensorTwistIso (M N : FrobeniusModuleCat σ) (b c : Rˣ) :
    M.twist b ⊗ N.twist c ≅ (M ⊗ N).twist (b * c) := by
  refine isoMkOfFrobenius (Iso.refl _) fun x ↦ ?_
  -- The identity module map acts on the common tensor product carrier.
  change (M.twist b ⊗ N.twist c).frobenius x = ((M ⊗ N).twist (b * c)).frobenius x
  have hl := DFunLike.congr_fun (tensorProduct_map_twist_frobenius M N b c) x
  have hr := (DFunLike.congr_fun (twist_frobenius (M ⊗ N) (b * c)) x).trans
    (congrArg (((b * c : Rˣ) : R) • ·) (tensor_frobenius_apply_map M N x))
  exact (tensor_frobenius_apply_map _ _ x).trans (hl.trans hr.symm)

/-- The comparison of tensor twists is the identity on the underlying tensor product. -/
@[simp] theorem tensorTwistIso_hom_hom_f (M N : FrobeniusModuleCat σ) (b c : Rˣ) :
    (tensorTwistIso M N b c).hom.hom.f = 𝟙 _ := isoMkOfFrobenius_hom_hom_f _ _

/-- The inverse tensor twist comparison is the identity on the underlying tensor product. -/
@[simp] theorem tensorTwistIso_inv_hom_f (M N : FrobeniusModuleCat σ) (b c : Rˣ) :
    (tensorTwistIso M N b c).inv.hom.f = 𝟙 _ := isoMkOfFrobenius_inv_hom_f _ _

/-- Coefficient extension commutes with the scalar twist, using the image of its unit. -/
def extendScalarsTwistIso {S : Type u} [CommRing S] {τ : S →+* S}
    (f : R →+* S) (hf : f.comp σ = τ.comp f) (M : FrobeniusModuleCat σ) (b : Rˣ) :
    (extendScalars f hf).obj (M.twist b) ≅
      ((extendScalars f hf).obj M).twist (Units.map f.toMonoidHom b) := by
  refine isoMkOfFrobenius (Iso.refl _) ?_
  apply map_extendScalars_frobenius f hf
  intro x
  -- Both models have the same scalar-extended carrier, and the comparison is its identity.
  change (1 : S) ⊗ₜ[R,f] (M.twist b).frobenius x =
    (((extendScalars f hf).obj M).twist (Units.map f.toMonoidHom b)).frobenius
      ((1 : S) ⊗ₜ[R,f] x)
  have hl := congrArg (fun y : M.carrier ↦ (1 : S) ⊗ₜ[R,f] y)
    (DFunLike.congr_fun (twist_frobenius M b) x)
  have hr := DFunLike.congr_fun
    (twist_frobenius ((extendScalars f hf).obj M) (Units.map f.toMonoidHom b))
    ((1 : S) ⊗ₜ[R,f] x)
  have hbalance := (ModuleCat.ExtendScalars.oneTmul f M.carrier).map_smulₛₗ (b : R) (M.frobenius x)
  simp only [ModuleCat.ExtendScalars.oneTmul_apply] at hbalance
  have hbase := congrArg (f (b : R) • ·) (extendScalars_frobenius_one_tmul f hf M x)
  exact hl.trans (hbalance.trans (hbase.symm.trans hr.symm))

/-- The coefficient extension comparison is the identity on the scalar-extended carrier. -/
@[simp] theorem extendScalarsTwistIso_hom_hom_f {S : Type u} [CommRing S] {τ : S →+* S}
    (f : R →+* S) (hf : f.comp σ = τ.comp f) (M : FrobeniusModuleCat σ) (b : Rˣ) :
    (extendScalarsTwistIso f hf M b).hom.hom.f = 𝟙 _ := isoMkOfFrobenius_hom_hom_f _ _

/-- The inverse coefficient extension comparison is the identity on the scalar-extended carrier. -/
@[simp] theorem extendScalarsTwistIso_inv_hom_f {S : Type u} [CommRing S] {τ : S →+* S}
    (f : R →+* S) (hf : f.comp σ = τ.comp f) (M : FrobeniusModuleCat σ) (b : Rˣ) :
    (extendScalarsTwistIso f hf M b).inv.hom.f = 𝟙 _ := isoMkOfFrobenius_inv_hom_f _ _

/-- The comparison between twisting and extending coefficients is natural in the module. -/
def extendScalarsTwistNatIso {S : Type u} [CommRing S] {τ : S →+* S}
    (f : R →+* S) (hf : f.comp σ = τ.comp f) (b : Rˣ) :
    twistFunctor b ⋙ extendScalars f hf ≅
      extendScalars f hf ⋙ twistFunctor (Units.map f.toMonoidHom b) :=
  NatIso.ofComponents (fun M ↦ extendScalarsTwistIso f hf M b) (fun g ↦ by
    apply isoMkOfFrobenius_hom_naturality _ _ _ _ _ _
    simp only [Functor.comp_map, Iso.refl_hom, twistFunctor_map_hom_f, extendScalars_map_hom_f]
    exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The component of the natural comparison at `M` is the canonical scalar-extension map. -/
@[simp] theorem extendScalarsTwistNatIso_hom_app {S : Type u} [CommRing S] {τ : S →+* S}
    (f : R →+* S) (hf : f.comp σ = τ.comp f) (b : Rˣ) (M : FrobeniusModuleCat σ) :
    (extendScalarsTwistNatIso f hf b).hom.app M = (extendScalarsTwistIso f hf M b).hom := (rfl)

/-- The inverse natural comparison at `M` is the inverse scalar-extension comparison. -/
@[simp] theorem extendScalarsTwistNatIso_inv_app {S : Type u} [CommRing S] {τ : S →+* S}
    (f : R →+* S) (hf : f.comp σ = τ.comp f) (b : Rˣ) (M : FrobeniusModuleCat σ) :
    (extendScalarsTwistNatIso f hf b).inv.app M = (extendScalarsTwistIso f hf M b).inv := (rfl)

/-- The essential image of scalar extension of finite projective modules along `f : R → S` is closed
under twists by the images of the units of `R`. -/
theorem essImage_extendScalarsFiniteProjective_twist {S : Type u} [CommRing S] {τ : S →+* S}
    {f : R →+* S} {hf : f.comp σ = τ.comp f} {M : (isFiniteProjective τ).FullSubcategory}
    (hM : (extendScalarsFiniteProjective f hf).essImage M) (b : Rˣ) :
    (extendScalarsFiniteProjective f hf).essImage ⟨M.obj.twist (Units.map f.toMonoidHom b),
      isFiniteProjective_twist M.property _⟩ := by
  obtain ⟨N, ⟨e⟩⟩ := hM
  refine ⟨⟨N.obj.twist b, isFiniteProjective_twist N.property b⟩, ⟨ObjectProperty.isoMk _ ?_⟩⟩
  exact extendScalarsTwistIso f hf N.obj b ≪≫
    (twistFunctor _).mapIso ((ObjectProperty.ι _).mapIso e)

/-- If the `d`-fold coefficient Frobenius is the identity, the Frobenius after `d * e` steps
of a scalar twist is the `e`-th power of the original linear `d`-fold Frobenius, scaled
by the twisted norm of the scalar of length `d * e`. -/
theorem twist_frobenius_iterate_mul (M : FrobeniusModuleCat σ) (b : Rˣ)
    {d : ℕ} (hd : (σ : R → R)^[d] = id) (e : ℕ) (x : M.carrier) :
    (M.twist b).frobenius^[d * e] x =
      (σ : R →* R).twistedNorm (d * e) (b : R) • ((M.frobenius.linearIterate hd) ^ e) x := by
  rw [twist_frobenius_iterate, Function.iterate_mul, pow_apply_eq_iterate,
    LinearMap.linearIterate_eq_semilinearIterate, LinearMap.coe_semilinearIterate]

/-- If the `d`-fold coefficient Frobenius is the identity, the Frobenius after `d * e` steps
of a fixed scalar twist is the `e`-th power of the original linear `d`-fold Frobenius,
scaled by the twist scalar to the power `d * e`. -/
theorem twist_frobenius_iterate_mul_of_fixed (M : FrobeniusModuleCat σ) (b : Rˣ)
    (hb : σ (b : R) = b) {d : ℕ} (hd : (σ : R → R)^[d] = id) (e : ℕ) (x : M.carrier) :
    (M.twist b).frobenius^[d * e] x =
      (b : R) ^ (d * e) • ((M.frobenius.linearIterate hd) ^ e) x := by
  rw [twist_frobenius_iterate_mul M b hd,
    (σ : R →* R).twistedNorm_eq_pow_of_apply_eq_self hb]

/-! ### Half Tate normalization -/

/-- The Frobenius of the twisted unit line with scalar `b` is `x ↦ b σ(x)`. -/
theorem twist_tensorUnit_frobenius_apply (b : Rˣ) (x : R) :
    ((𝟙_ (FrobeniusModuleCat σ)).twist b).frobenius x = (b : R) * σ x :=
  (DFunLike.congr_fun (twist_frobenius (𝟙_ (FrobeniusModuleCat σ)) b) x).trans <|
    congrArg (fun y : R ↦ (b : R) * y) (tensorUnit_frobenius_apply x)

/-- On the twisted unit line the `d`-fold Frobenius takes the generator `1` to the
twisted norm of the scalar. -/
theorem twist_tensorUnit_frobenius_iterate_one (b : Rˣ) (d : ℕ) :
    ((𝟙_ (FrobeniusModuleCat σ)).twist b).frobenius^[d] (1 : R) =
      (σ : R →* R).twistedNorm d (b : R) := by
  -- The carrier of the tensor unit is `R`, so its Frobenius acts on `R`.
  let F : R → R := (𝟙_ (FrobeniusModuleCat σ)).frobenius
  have h : Function.IsFixedPt F 1 :=
    (tensorUnit_frobenius_apply (σ := σ) 1).trans (map_one σ)
  have hi : F^[d] 1 = 1 := h.iterate d
  calc
    _ = (σ : R →* R).twistedNorm d (b : R) • F^[d] 1 :=
      twist_frobenius_iterate (𝟙_ (FrobeniusModuleCat σ)) b d (1 : R)
    _ = _ := by rw [hi, smul_eq_mul, mul_one]

/-- On the twisted unit line the `d`-fold Frobenius takes the generator `1` to `b^d`
when the twist scalar is fixed. With `b = c_q⁻¹` this is the half Tate scalar at degree `d`. -/
theorem twist_tensorUnit_frobenius_iterate_one_of_fixed
    (b : Rˣ) (hb : σ (b : R) = b) (d : ℕ) :
    ((𝟙_ (FrobeniusModuleCat σ)).twist b).frobenius^[d] (1 : R) = (b : R) ^ d := by
  rw [twist_tensorUnit_frobenius_iterate_one,
    (σ : R →* R).twistedNorm_eq_pow_of_apply_eq_self hb]

/-- The rank-one twist of the tensor unit acts by tensor product. -/
def twistTensorUnitIso (M : FrobeniusModuleCat σ) (b : Rˣ) :
    (𝟙_ (FrobeniusModuleCat σ)).twist b ⊗ M ≅ M.twist b := by
  refine isoMkOfFrobenius (λ_ M.carrier) ?_
  intro x
  let U := 𝟙_ (FrobeniusModuleCat σ)
  have hmap : TensorProduct.map (U.twist b).frobenius M.frobenius =
      (b : R) • TensorProduct.map U.frobenius M.frobenius := by
    simpa only [twist_frobenius, Units.val_one, one_smul, mul_one] using
      tensorProduct_map_twist_frobenius U M b 1
  have hF : (U.twist b ⊗ M).frobenius x = (b : R) • (U ⊗ M).frobenius x :=
    (tensor_frobenius_apply_map _ _ x).trans ((DFunLike.congr_fun hmap x).trans
      (congrArg ((b : R) • ·) (tensor_frobenius_apply_map U M x).symm))
  have h := map_frobenius (λ_ M).hom x
  rw [leftUnitor_hom_hom_f] at h
  exact (congrArg (λ_ M.carrier).hom hF).trans ((map_smul _ _ _).trans
    ((congrArg ((b : R) • ·) h).trans (DFunLike.congr_fun (twist_frobenius M b) _).symm))

/-- The rank-one tensor comparison induces the usual left unitor on the underlying module. -/
@[simp] theorem twistTensorUnitIso_hom_hom_f (M : FrobeniusModuleCat σ) (b : Rˣ) :
    (twistTensorUnitIso M b).hom.hom.f = (λ_ M.carrier).hom :=
  isoMkOfFrobenius_hom_hom_f _ _

/-- The inverse rank-one tensor comparison induces the inverse left unitor. -/
@[simp] theorem twistTensorUnitIso_inv_hom_f (M : FrobeniusModuleCat σ) (b : Rˣ) :
    (twistTensorUnitIso M b).inv.hom.f = (λ_ M.carrier).inv :=
  isoMkOfFrobenius_inv_hom_f _ _

/-- For a chosen square root `c` of the unit `q`, two half Tate twists give the Tate twist.
This equality uses the positive Tate twist convention, with scalar `q⁻¹`. -/
theorem twist_inv_twist_inv_of_sq (M : FrobeniusModuleCat σ) {c q : Rˣ} (hc : c ^ 2 = q) :
    (M.twist c⁻¹).twist c⁻¹ = M.twist q⁻¹ := by
  rw [twist_twist, ← mul_inv, ← pow_two, hc]

/-- The tensor square of the half Tate line is the Tate line. -/
def halfTateLineTensorSelfIso {c q : Rˣ} (hc : c ^ 2 = q) :
    (𝟙_ (FrobeniusModuleCat σ)).twist c⁻¹ ⊗ (𝟙_ (FrobeniusModuleCat σ)).twist c⁻¹ ≅
      (𝟙_ (FrobeniusModuleCat σ)).twist q⁻¹ :=
  twistTensorUnitIso _ _ ≪≫ eqToIso (twist_inv_twist_inv_of_sq _ hc)

/-- The half Tate square comparison induces the left unitor on the underlying modules. -/
@[simp] theorem halfTateLineTensorSelfIso_hom_hom_f {c q : Rˣ} (hc : c ^ 2 = q) :
    (halfTateLineTensorSelfIso (σ := σ) hc).hom.hom.f =
      (λ_ (𝟙_ (FrobeniusModuleCat σ)).carrier).hom := by
  rw [halfTateLineTensorSelfIso, Iso.trans_hom, comp_hom_f, twistTensorUnitIso_hom_hom_f,
    eqToIso.hom, ← forget_map, eqToHom_map]
  exact Category.comp_id _

/-- The inverse half Tate square comparison induces the inverse left unitor. -/
@[simp] theorem halfTateLineTensorSelfIso_inv_hom_f {c q : Rˣ} (hc : c ^ 2 = q) :
    (halfTateLineTensorSelfIso (σ := σ) hc).inv.hom.f =
      (λ_ (𝟙_ (FrobeniusModuleCat σ)).carrier).inv := by
  rw [halfTateLineTensorSelfIso, Iso.trans_inv, comp_hom_f, twistTensorUnitIso_inv_hom_f,
    eqToIso.inv, ← forget_map, eqToHom_map]
  exact Category.id_comp _

/-- Twisting scales the trace of the linear Frobenius iterate by the twisted norm. -/
theorem trace_twist_linearIterate (M : FrobeniusModuleCat σ) (b : Rˣ)
    {d : ℕ} (hd : (σ : R → R)^[d] = id) :
    LinearMap.trace R M.carrier ((M.twist b).frobenius.linearIterate hd) =
      (σ : R →* R).twistedNorm d (b : R) *
        LinearMap.trace R M.carrier (M.frobenius.linearIterate hd) := by
  rw [twist_linearIterate M b hd, map_smul, smul_eq_mul]

/-- The trace of the linear iterate of a fixed scalar twist is scaled by the corresponding
power of the scalar. -/
theorem trace_twist_linearIterate_of_fixed (M : FrobeniusModuleCat σ) (b : Rˣ)
    (hb : σ (b : R) = b) {d : ℕ} (hd : (σ : R → R)^[d] = id) :
    LinearMap.trace R M.carrier ((M.twist b).frobenius.linearIterate hd) =
      (b : R) ^ d * LinearMap.trace R M.carrier (M.frobenius.linearIterate hd) := by
  rw [twist_linearIterate_of_fixed M b hb hd, map_smul, smul_eq_mul]

/-- If `c_q` is fixed by the coefficient Frobenius, the trace after `d` steps of a twist by
`c_q⁻ᵏ` is the trace of the original linear Frobenius multiplied by `c_q⁻ᵈᵏ`. In the
Kloosterman normalization `k` is one less than the rank. -/
theorem trace_twist_inv_pow_linearIterate (M : FrobeniusModuleCat σ) (c : Rˣ)
    (hc : σ (c : R) = c) (k : ℕ) {d : ℕ} (hd : (σ : R → R)^[d] = id) :
    LinearMap.trace R M.carrier ((M.twist (c⁻¹ ^ k)).frobenius.linearIterate hd) =
      ((c⁻¹ : Rˣ) : R) ^ (d * k) * LinearMap.trace R M.carrier (M.frobenius.linearIterate hd) := by
  have hcu : Units.map σ.toMonoidHom c = c := Units.ext hc
  have hbu : Units.map σ.toMonoidHom (c⁻¹ ^ k) = c⁻¹ ^ k := by
    rw [map_pow, map_inv, hcu]
  have hb : σ ((c⁻¹ ^ k : Rˣ) : R) = ((c⁻¹ ^ k : Rˣ) : R) := congrArg Units.val hbu
  rw [trace_twist_linearIterate_of_fixed M _ hb hd]
  simp [pow_mul, mul_comm d k]

end TauCeti.FrobeniusModuleCat
