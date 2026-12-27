/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.Existence
public import TauCeti.NumberTheory.LocalField.Unramified.Points
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.SemilinearTranslation
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.SlopeSpace.Basic
import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# The Newton morphism under an inner twist

Let `L/E` be a field extension with an automorphism `σ`, let `π ∈ L` be nonzero and fixed by `σ`,
and let `G` and `G'` be affine groups over `E`. Let `b ∈ G(L)`, and let `f : G'_L → G_L` be a
homomorphism over `L` with

`f = Ad(b) ∘ σ(f)`.

For example, `f` can be the inverse of an isomorphism `ψ : G_L ≅ G'_L` with `σ(ψ) = ψ ∘ Ad(b)`, as
for an inner twist of `G`. Then `f(σ(c)) = b σ(f(c)) b⁻¹` for `c ∈ G'(L)`, so `c ↦ f(c) b` carries
`σ`-conjugate elements of `G'(L)` to `σ`-conjugate elements of `G(L)`. This file computes the
Newton morphism of `f(c) b`, if the Newton morphisms in the formula are defined, that is, if the
functions on the groups have slope decompositions for `b`, `c` and `f(c) b`:

`ν_{f(c) b} = ν_b · f(ν_c)`.

It also shows that `ν_b` commutes with the image of `f`. Hence `ν_b` is central if `f` is
schematically dominant, that is, injective on coordinate rings, in particular if `f` is an
isomorphism.

Over the completed maximal unramified extension `Breve E` of a nonarchimedean local field `E` all
Newton morphisms are defined. There the results are also stated for an isomorphism `ψ` with
`σ(ψ) = ψ ∘ Ad(b)`. For `G' = G` and `ψ = id` this relation says that `b` is central, and the
formula is `ν_{b c} = ν_b ν_c`. If `G` is commutative, for instance a torus, it holds for all `b`
and `c`.

## Implementation notes

Put `d = f(c) b`. The function `(x, y) ↦ z(x f(y))` on `G × G'`, for `z` a function on `G`, depends
on `z` in a way that intertwines the semilinear operators of `d` on the functions on `G_L` and of
`(b, c)` on the functions on `(G × G')_L` (`mulHom_semilinear`). So it preserves slopes. The slope
spaces of `(b, c)` are spanned by the products of functions on `G_L` and on `G'_L` whose slopes for
`b` and `c` have the given sum (`LinearMap.slopeSpace_tensorProductMap`). So the values of `γ ν_b`
at functions of a given slope (`mul_mapValue_newtonHom_apply`) give `ν_b f(g ν_c) = f(g) ν_d` for
every point `g` of `G'`. The two results are the cases `g = 1` and `c = 1` of this identity.

## Main results

* `TauCeti.SlopeProtorus.toConv_newtonHom_eq_mul`,
  `TauCeti.MaxUnramifiedCompletion.toConv_newtonHom_eq_mul`: the formula for `ν_{f(c) b}`, for a
  general `L` and for the completed maximal unramified extension of a local field.
* `TauCeti.SlopeProtorus.commute_mapValue_newtonHom_mapDomain`: `ν_b` commutes with the image of
  `f`.
* `TauCeti.SlopeProtorus.isCentralPoint_newtonHom_of_injective`,
  `TauCeti.MaxUnramifiedCompletion.isCentralPoint_newtonHom_of_injective`: `ν_b` is central if `f`
  is schematically dominant.
* `TauCeti.MaxUnramifiedCompletion.toConv_newtonHom_innerTwist`,
  `TauCeti.MaxUnramifiedCompletion.isCentralPoint_newtonHom_of_scalarConj_eq`: the formula
  `ν_{ψ⁻¹(c) b} = ν_b ψ⁻¹(ν_c)` and the centrality of `ν_b`, for an isomorphism `ψ` with
  `σ(ψ) = ψ ∘ Ad(b)`.
* `TauCeti.MaxUnramifiedCompletion.toConv_newtonHom_mul_of_isCentralPoint`,
  `TauCeti.MaxUnramifiedCompletion.toConv_newtonHom_mul`: the Newton morphism of a product `b c`,
  for central `b` and for commutative `G`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §5.
* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997).
-/

public section

open CategoryTheory Multiplicative ValuativeRel WithConv
open TauCeti.Bialgebra.TensorProduct TauCeti.CommHopfAlgCat TauCeti.GaloisPoints
open scoped TensorProduct

namespace TauCeti.SlopeProtorus

section Translation

variable {R A A' K : Type*} [CommSemiring R] [CommSemiring A] [HopfAlgebra R A] [CommSemiring A']
  [HopfAlgebra R A'] [CommSemiring K] [HopfAlgebra R K]

/-- In terms of points: if `f = b f' b⁻¹`, then `x f'(y)`, evaluated at `(x b, y c)`, is
`x f(y) f(c) b`. -/
private theorem mapValue_rightTranslation_mul (l : A →ₐc[R] K) (r : A' →ₐc[R] K)
    {f f' : A →ₐc[R] A'} (p : WithConv (K →ₐ[R] R)) (hf : f'.comp
      (HopfAlgebra.pointConjugationBialgEquiv (BialgHom.mapDomain l p)).toBialgHom = f) :
    AlgHom.mapValue (HopfAlgebra.rightTranslationAlgHom p)
        (toConv l.toAlgHom * toConv (r.comp f').toAlgHom) =
      toConv l.toAlgHom * toConv (r.comp f).toAlgHom * AlgHom.mapValue (Algebra.ofId R K)
        (BialgHom.mapDomain f (BialgHom.mapDomain r p) * BialgHom.mapDomain l p) := by
  have h (z : WithConv (A' →ₐ[R] K)) :
      AlgHom.mapValue (Algebra.ofId R K) (BialgHom.mapDomain l p) * BialgHom.mapDomain f' z =
        BialgHom.mapDomain f z * AlgHom.mapValue (Algebra.ofId R K) (BialgHom.mapDomain l p) := by
    rw [← hf, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
      HopfAlgebra.mapDomain_pointConjugationBialgEquiv, inv_mul_cancel_right]
  calc
    _ = toConv l.toAlgHom * AlgHom.mapValue (Algebra.ofId R K) (BialgHom.mapDomain l p) *
        BialgHom.mapDomain f' (toConv r.toAlgHom *
          AlgHom.mapValue (Algebra.ofId R K) (BialgHom.mapDomain r p)) := by
      simp only [map_mul, BialgHom.mapValue_rightTranslationAlgHom, BialgHom.mapDomain_comp,
        MonoidHom.comp_apply, BialgHom.mapDomain_toConv_toAlgHom, BialgHom.mapDomain_mapValue_apply]
    _ = toConv l.toAlgHom * (BialgHom.mapDomain f (toConv r.toAlgHom *
          AlgHom.mapValue (Algebra.ofId R K) (BialgHom.mapDomain r p)) *
        AlgHom.mapValue (Algebra.ofId R K) (BialgHom.mapDomain l p)) := by rw [mul_assoc, h]
    _ = _ := by
      simp only [map_mul, BialgHom.mapDomain_toConv_toAlgHom, BialgHom.mapDomain_mapValue_apply,
        mul_assoc]

/-- `mapValue_rightTranslation_mul` on functions. -/
private theorem mul_rightTranslationAlgHom_apply (l : A →ₐc[R] K) (r : A' →ₐc[R] K)
    {f f' : A →ₐc[R] A'} (p : WithConv (K →ₐ[R] R)) (hf : f'.comp
      (HopfAlgebra.pointConjugationBialgEquiv (BialgHom.mapDomain l p)).toBialgHom = f)
    (x : A) :
    (toConv l.toAlgHom * toConv (r.comp f).toAlgHom).ofConv (HopfAlgebra.rightTranslationAlgHom
        (BialgHom.mapDomain f (BialgHom.mapDomain r p) * BialgHom.mapDomain l p) x) =
      HopfAlgebra.rightTranslationAlgHom p
        ((toConv l.toAlgHom * toConv (r.comp f').toAlgHom).ofConv x) := by
  have h := (HopfAlgebra.comp_rightTranslationAlgHom _ _).trans
    (mapValue_rightTranslation_mul l r p hf).symm
  rw [AlgHom.mapValue_apply] at h
  exact DFunLike.congr_fun (toConv_injective h) x

/-- A point `φ` of `K` sends the product of `l` and `r ∘ f` to the product of its images. -/
private theorem mapDomain_mul_mapDomain_comp_apply {B : Type*} [CommSemiring B] [Algebra R B]
    (l : A →ₐc[R] K) (r : A' →ₐc[R] K) (f : A →ₐc[R] A') (φ : WithConv (K →ₐ[R] B)) (x : A) :
    φ.ofConv ((toConv l.toAlgHom * toConv (r.comp f).toAlgHom).ofConv x) =
      (BialgHom.mapDomain l φ * BialgHom.mapDomain f (BialgHom.mapDomain r φ)).ofConv x := by
  have h := map_mul (AlgHom.mapValue φ.ofConv) (toConv l.toAlgHom) (toConv (r.comp f).toAlgHom)
  rw [← BialgHom.mapDomain_toConv, ← BialgHom.mapDomain_toConv, toConv_ofConv,
    BialgHom.mapDomain_comp, MonoidHom.comp_apply, AlgHom.mapValue_apply] at h
  exact DFunLike.congr_fun (toConv_injective h) x

end Translation

universe u

variable {E L H H' : Type u} [Field E] [Field L] [Algebra E L] [CommRing H] [HopfAlgebra E H]
  [CommRing H'] [HopfAlgebra E H'] {σ : L ≃ₐ[E] L}

variable (E L H H') in
/-- The coordinate map of the projection `(G × G')_L → G_L`. -/
private noncomputable abbrev left : L ⊗[E] H →ₐc[L] L ⊗[E] (H ⊗[E] H') :=
  Bialgebra.TensorProduct.map (BialgHom.id L L) (includeLeft (R := E))

variable (E L H H') in
/-- The coordinate map of the projection `(G × G')_L → G'_L`. -/
private noncomputable abbrev right : L ⊗[E] H' →ₐc[L] L ⊗[E] (H ⊗[E] H') :=
  Bialgebra.TensorProduct.map (BialgHom.id L L) (includeRight (R := E))

variable (H H') in
/-- The map `z ↦ ((x, y) ↦ z(x f(y)))` from functions on `G_L` to functions on `(G × G')_L`. -/
private noncomputable def mulHom (f : L ⊗[E] H →ₐc[L] L ⊗[E] H') :
    L ⊗[E] H →ₐ[L] L ⊗[E] (H ⊗[E] H') :=
  ofConv (toConv (left E L H H').toAlgHom * toConv ((right E L H H').comp f).toAlgHom)

/-- The Galois conjugate of `z ↦ ((x, y) ↦ z(x f(y)))` is the same map for the conjugate of `f`. -/
private theorem scalarConj_mulHom (f : L ⊗[E] H →ₐc[L] L ⊗[E] H') :
    (mulHom H H' f).scalarConj σ = mulHom H H' (f.scalarConj σ) := by
  apply toConv_injective
  have h (g : L ⊗[E] H →ₐc[L] L ⊗[E] (H ⊗[E] H')) :
      scalarConjPoints (H := .of E H) σ (toConv g.toAlgHom) = toConv (g.scalarConj σ).toAlgHom :=
    (toConv_scalarConj_toAlgHom (H := .of E H) (G := .of E (H ⊗[E] H')) σ g).symm
  trans scalarConjPoints (H := .of E H) σ (toConv (mulHom H H' f))
  · refine WithConv.ext ((AlgHom.liftEquiv E L H _).symm.injective (AlgHom.ext fun a ↦ ?_))
    simpa using (scalarConjPoints_apply_one_tmul (H := .of E H) σ (toConv (mulHom H H' f)) a).symm
  · rw [mulHom, toConv_ofConv, map_mul, h, h, BialgHom.scalarConj_comp,
      BialgHom.scalarConj_baseChange, BialgHom.scalarConj_baseChange, mulHom, toConv_ofConv]

/-- **The comparison map respects the semilinear operators.** Let `p = (b, c)` be a point of
`G × G'` and `d = f(c) b`. The map `z ↦ ((x, y) ↦ z(x f(y)))` intertwines the operators of `d`
and `p`. -/
private theorem mulHom_semilinear {f : L ⊗[E] H →ₐc[L] L ⊗[E] H'} {d : WithConv (H →ₐ[E] L)}
    {p : WithConv (H ⊗[E] H' →ₐ[E] L)}
    (hf : (f.scalarConj σ).comp (HopfAlgebra.pointConjugationBialgEquiv
      (AlgHom.baseChangePointsMulEquiv (K := L) (BialgHom.mapDomain includeLeft p))).toBialgHom = f)
    (hd : AlgHom.baseChangePointsMulEquiv (K := L) d =
      BialgHom.mapDomain f
          (AlgHom.baseChangePointsMulEquiv (K := L) (BialgHom.mapDomain includeRight p)) *
        AlgHom.baseChangePointsMulEquiv (K := L) (BialgHom.mapDomain includeLeft p))
    (y : L ⊗[E] H) :
    mulHom H H' f (Comodule.semilinearEndOfPoint H (σ : L →ₐ[E] L) d y) =
      Comodule.semilinearEndOfPoint (H ⊗[E] H') (σ : L →ₐ[E] L) p (mulHom H H' f y) := by
  rw [BialgHom.baseChangePointsMulEquiv_mapDomain] at hf
  rw [BialgHom.baseChangePointsMulEquiv_mapDomain,
    BialgHom.baseChangePointsMulEquiv_mapDomain] at hd
  have h := mul_rightTranslationAlgHom_apply (R := L) (A := L ⊗[E] H) (A' := L ⊗[E] H')
    (K := L ⊗[E] (H ⊗[E] H')) (left E L H H') (right E L H H') (f := f) (f' := f.scalarConj σ)
    (AlgHom.baseChangePointsMulEquiv (K := L) p) hf (σ • y)
  rw [← hd] at h
  have hσ : mulHom H H' (f.scalarConj σ) (σ • y) = σ • mulHom H H' f y := by
    rw [← scalarConj_mulHom, AlgHom.scalarConj_apply]
    exact congrArg (fun z ↦ σ • mulHom H H' f z) (inv_smul_smul σ y)
  rw [Comodule.semilinearEndOfPoint_regular_apply, Comodule.semilinearEndOfPoint_regular_apply,
    ScalarAut.rTensor_toLinearMap_eq_smul, ScalarAut.rTensor_toLinearMap_eq_smul, ← hσ]
  simpa only [mulHom] using h

/-- The points of `(G × G')_L` are the pairs of points of `G_L` and `G'_L`. -/
private theorem exists_mapDomain_left_right {B : Type*} [CommSemiring B] [Algebra L B]
    (g₁ : WithConv (L ⊗[E] H →ₐ[L] B)) (g₂ : WithConv (L ⊗[E] H' →ₐ[L] B)) :
    ∃ γ : WithConv (L ⊗[E] (H ⊗[E] H') →ₐ[L] B),
      BialgHom.mapDomain (R := L) (H₂ := L ⊗[E] (H ⊗[E] H')) (left E L H H') γ = g₁ ∧
        BialgHom.mapDomain (R := L) (H₂ := L ⊗[E] (H ⊗[E] H')) (right E L H H') γ = g₂ := by
  let _ : Algebra E B := Algebra.compHom B (algebraMap E L)
  have : IsScalarTower E L B := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨p, hp⟩ := AffineGroup.Product.pointsMulEquiv.surjective
    ((AlgHom.baseChangePointsMulEquiv (K := L)).symm g₁,
      (AlgHom.baseChangePointsMulEquiv (K := L)).symm g₂)
  rw [AffineGroup.Product.pointsMulEquiv_apply, Prod.mk.injEq] at hp
  refine ⟨AlgHom.baseChangePointsMulEquiv (K := L) p, ?_, ?_⟩
  · rw [← BialgHom.baseChangePointsMulEquiv_mapDomain, hp.1, MulEquiv.apply_symm_apply]
  · rw [← BialgHom.baseChangePointsMulEquiv_mapDomain, hp.2, MulEquiv.apply_symm_apply]

/-- The equivalence `(L ⊗ H) ⊗ (L ⊗ H') ≃ L ⊗ (H ⊗ H')` multiplies functions on `G_L` and `G'_L`. -/
private theorem baseChangeTensorAlgEquiv_symm_apply_tmul (x : L ⊗[E] H) (y : L ⊗[E] H') :
    (Algebra.TensorProduct.baseChangeTensorAlgEquiv E L H H').symm (x ⊗ₜ[L] y) =
      left E L H H' x * right E L H H' y := by
  induction x with
  | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, add_mul, hx, hx']
  | tmul a x =>
    induction y with
    | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, mul_add, hy, hy']
    | tmul a' y => simp

/-- The multiplication `x ⊗ y ↦ ((s, t) ↦ x(s) y(t))` intertwines the tensor product of the
semilinear operators of the components of a point `p` of `G × G'` with the operator of `p`. -/
private theorem baseChangeTensorAlgEquiv_symm_semilinear (p : WithConv (H ⊗[E] H' →ₐ[E] L))
    (t : (L ⊗[E] H) ⊗[L] (L ⊗[E] H')) :
    (Algebra.TensorProduct.baseChangeTensorAlgEquiv E L H H').symm (TensorProduct.map
        (Comodule.semilinearEndOfPoint H (σ : L →ₐ[E] L) (BialgHom.mapDomain includeLeft p))
        (Comodule.semilinearEndOfPoint H' (σ : L →ₐ[E] L) (BialgHom.mapDomain includeRight p)) t) =
      Comodule.semilinearEndOfPoint (H ⊗[E] H') (σ : L →ₐ[E] L) p
        ((Algebra.TensorProduct.baseChangeTensorAlgEquiv E L H H').symm t) := by
  have hi {C : Type u} [CommRing C] [HopfAlgebra E C] (i : C →ₐc[E] H ⊗[E] H') (x : L ⊗[E] C) :
      Bialgebra.TensorProduct.map (BialgHom.id L L) i
          (Comodule.semilinearEndOfPoint C (σ : L →ₐ[E] L) (BialgHom.mapDomain i p) x) =
        Comodule.semilinearEndOfPoint (H ⊗[E] H') (σ : L →ₐ[E] L) p
          (Bialgebra.TensorProduct.map (BialgHom.id L L) i x) := by
    have hi : i.toLinearMap = (i : C →ₗ[E] H ⊗[E] H') :=
      LinearMap.ext (BialgHom.toCoalgHom_apply i)
    simpa only [hi, BialgHom.coe_tensorProduct_map_id] using
      i.baseChange_semilinearEndOfPoint_regular (σ : L →ₐ[E] L) p x
  induction t with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    rw [TensorProduct.map_tmul, baseChangeTensorAlgEquiv_symm_apply_tmul,
      baseChangeTensorAlgEquiv_symm_apply_tmul, hi, hi,
      Comodule.isRightComoduleAlgebra_regular.semilinearEndOfPoint_mul]

section Newton

variable {π : L} (hπ : π ≠ 0) (hσπ : (σ : L →ₐ[E] L) π = π)

include hπ hσπ in
/-- Let `γ` and `δ` be points of `G × G'` with values in `B`, and let `χ` be a homomorphism from the
additive group of `ℚ` to `B`. If the values of the components of `δ` at functions of slope `r` for
the components of `p` differ from those of `γ` by the factor `χ r`, then the values of `δ` at
functions of slope `q` for `p` differ from those of `γ` by the factor `χ q`. -/
private theorem apply_eq_mul_of_mem_slopeSpace {B : Type*} [CommSemiring B] [Algebra L B]
    (χ : Multiplicative ℚ →* B) {p : WithConv (H ⊗[E] H' →ₐ[E] L)}
    (hp : ⨆ r, (Comodule.semilinearEndOfPoint H' (σ : L →ₐ[E] L)
      (BialgHom.mapDomain includeRight p)).slopeSpace π r = ⊤)
    {γ δ : L ⊗[E] (H ⊗[E] H') →ₐ[L] B}
    (hl : ∀ r, ∀ x ∈ (Comodule.semilinearEndOfPoint H (σ : L →ₐ[E] L)
      (BialgHom.mapDomain includeLeft p)).slopeSpace π r,
        δ (left E L H H' x) = γ (left E L H H' x) * χ (ofAdd r))
    (hr : ∀ r, ∀ y ∈ (Comodule.semilinearEndOfPoint H' (σ : L →ₐ[E] L)
      (BialgHom.mapDomain includeRight p)).slopeSpace π r,
        δ (right E L H H' y) = γ (right E L H H' y) * χ (ofAdd r))
    {q : ℚ} {z : L ⊗[E] (H ⊗[E] H')}
    (hz : z ∈ (Comodule.semilinearEndOfPoint (H ⊗[E] H') (σ : L →ₐ[E] L) p).slopeSpace π q) :
    δ z = γ z * χ (ofAdd q) := by
  let m := Algebra.TensorProduct.baseChangeTensorAlgEquiv E L H H'
  have hm (y : L ⊗[E] (H ⊗[E] H')) :
      m (Comodule.semilinearEndOfPoint (H ⊗[E] H') (σ : L →ₐ[E] L) p y) = TensorProduct.map
        (Comodule.semilinearEndOfPoint H (σ : L →ₐ[E] L) (BialgHom.mapDomain includeLeft p))
        (Comodule.semilinearEndOfPoint H' (σ : L →ₐ[E] L) (BialgHom.mapDomain includeRight p))
        (m y) := by
    refine m.eq_symm_apply.1 ?_
    rw [baseChangeTensorAlgEquiv_symm_semilinear, m.symm_apply_apply]
  have hz' := LinearMap.map_mem_slopeSpace m.toLinearMap hm hz
  rw [LinearMap.slopeSpace_tensorProductMap (Φ := Comodule.semilinearEndOfPoint H (σ : L →ₐ[E] L)
    (BialgHom.mapDomain includeLeft p)) hσπ hπ hp] at hz'
  let F : (L ⊗[E] H) ⊗[L] (L ⊗[E] H') →ₗ[L] B := δ.toLinearMap ∘ₗ m.symm.toLinearMap
  let F' : (L ⊗[E] H) ⊗[L] (L ⊗[E] H') →ₗ[L] B :=
    LinearMap.mulRight L (χ (ofAdd q)) ∘ₗ γ.toLinearMap ∘ₗ m.symm.toLinearMap
  suffices h : m z ∈ LinearMap.eqLocus F F' by simpa [F, F'] using h
  refine iSup_le (fun r ↦ Submodule.map₂_le.2 fun x hx y hy ↦ ?_) hz'
  have hχ : χ (ofAdd q) = χ (ofAdd r) * χ (ofAdd (q - r)) := by
    rw [← map_mul, ← ofAdd_add, add_sub_cancel]
  simp only [LinearMap.mem_eqLocus, TensorProduct.mk_apply, F, F', LinearMap.comp_apply,
    LinearMap.mulRight_apply, AlgHom.toLinearMap_apply, AlgEquiv.toLinearMap_apply, m,
    baseChangeTensorAlgEquiv_symm_apply_tmul, map_mul, hl r x hx, hr (q - r) y hy, hχ]
  exact mul_mul_mul_comm ..

variable {f : L ⊗[E] H →ₐc[L] L ⊗[E] H'} {b d : WithConv (H →ₐ[E] L)} {c : WithConv (H' →ₐ[E] L)}
  (hb : DirectSum.IsInternal
    ((Comodule.semilinearEndOfPoint H (σ : L →ₐ[E] L) b).slopeSpace π))
  (hc : DirectSum.IsInternal
    ((Comodule.semilinearEndOfPoint H' (σ : L →ₐ[E] L) c).slopeSpace π))
  (hd : DirectSum.IsInternal
    ((Comodule.semilinearEndOfPoint H (σ : L →ₐ[E] L) d).slopeSpace π))

/-- **The common form of the two results**: `ν_b(u) f(g ν_c(u)) = f(g) ν_d(u)`, for `d = f(c) b` and
points `u` of the slope protorus and `g` of `G'` with values in `B`. -/
private theorem mapValue_newtonHom_mul_mapDomain_mul
    (hf : (f.scalarConj σ).comp (HopfAlgebra.pointConjugationBialgEquiv
      (AlgHom.baseChangePointsMulEquiv (K := L) b)).toBialgHom = f)
    (hbc : AlgHom.baseChangePointsMulEquiv (K := L) d =
      BialgHom.mapDomain f (AlgHom.baseChangePointsMulEquiv (K := L) c) *
        AlgHom.baseChangePointsMulEquiv (K := L) b)
    {B : Type*} [CommSemiring B] [Algebra L B] (u : CoordinateRing L →ₐ[L] B)
    (g : WithConv (L ⊗[E] H' →ₐ[L] B)) :
    AlgHom.mapValue u (toConv (newtonHom hπ hσπ hb).toAlgHom) *
        BialgHom.mapDomain f
          (g * AlgHom.mapValue u (toConv (newtonHom hπ hσπ hc).toAlgHom)) =
      BialgHom.mapDomain f g *
        AlgHom.mapValue u (toConv (newtonHom hπ hσπ hd).toAlgHom) := by
  -- Write `b` and `c` as the components of a point `p` of `G × G'`.
  obtain ⟨p, hp⟩ := AffineGroup.Product.pointsMulEquiv.surjective (b, c)
  rw [AffineGroup.Product.pointsMulEquiv_apply, Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  -- The points `γ = (1, g)` and `δ = (ν_b(u), g ν_c(u))` of `G × G'`.
  obtain ⟨γ, hγl, hγr⟩ := exists_mapDomain_left_right (H := H) 1 g
  obtain ⟨δ, hδl, hδr⟩ := exists_mapDomain_left_right
    (AlgHom.mapValue u (toConv (newtonHom hπ hσπ hb).toAlgHom))
    (g * AlgHom.mapValue u (toConv (newtonHom hπ hσπ hc).toAlgHom))
  -- Compare the values at the functions `x` of slope `q` for `d`.
  refine WithConv.ext (Submodule.hom_ext_of_iSup_eq_top hd.submodule_iSup_eq_top fun q x hx ↦ ?_)
  have hx' : mulHom H H' f x ∈
      (Comodule.semilinearEndOfPoint (H ⊗[E] H') (σ : L →ₐ[E] L) p).slopeSpace π q :=
    LinearMap.map_mem_slopeSpace (mulHom H H' f).toLinearMap (mulHom_semilinear hf hbc) hx
  let χ : Multiplicative ℚ →* B := (u : CoordinateRing L →* B).comp (MonoidAlgebra.of L _)
  have hχ (r : ℚ) : χ (ofAdd r) = u (MonoidAlgebra.single (ofAdd r) 1) := by
    simp only [χ, MonoidHom.comp_apply, MonoidHom.coe_ofClass, MonoidAlgebra.of_apply]
  have key := apply_eq_mul_of_mem_slopeSpace hπ hσπ χ
    hc.submodule_iSup_eq_top (γ := γ.ofConv) (δ := δ.ofConv)
    (fun r x hx ↦ by
      have h := mul_mapValue_newtonHom_apply hπ hσπ hb 1 u hx
      rwa [one_mul, ← hδl, ← hγl, BialgHom.mapDomain_apply_apply, BialgHom.mapDomain_apply_apply,
        ← hχ] at h)
    (fun r y hy ↦ by
      have h := mul_mapValue_newtonHom_apply hπ hσπ hc g u hy
      rwa [← hδr, ← hγr, BialgHom.mapDomain_apply_apply, BialgHom.mapDomain_apply_apply,
        ← hχ] at h) hx'
  rw [mulHom, mapDomain_mul_mapDomain_comp_apply (R := L) (K := L ⊗[E] (H ⊗[E] H')),
    mapDomain_mul_mapDomain_comp_apply (R := L) (K := L ⊗[E] (H ⊗[E] H')), hδl, hδr, hγl, hγr,
    one_mul, hχ] at key
  exact key.trans (mul_mapValue_newtonHom_apply hπ hσπ hd _ u hx).symm

/-- **The Newton formula for a twisted-equivariant homomorphism.** Let `f : G' → G` be a
homomorphism of affine groups over `L` with `f = Ad(b) ∘ σ(f)`. For `c ∈ G'(L)` the Newton morphism
of `d = f(c) b` is `ν_d = ν_b f(ν_c)`. -/
theorem toConv_newtonHom_eq_mul
    (hf : (f.scalarConj σ).comp (HopfAlgebra.pointConjugationBialgEquiv
      (AlgHom.baseChangePointsMulEquiv (K := L) b)).toBialgHom = f)
    (hbc : AlgHom.baseChangePointsMulEquiv (K := L) d =
      BialgHom.mapDomain f (AlgHom.baseChangePointsMulEquiv (K := L) c) *
        AlgHom.baseChangePointsMulEquiv (K := L) b) :
    toConv (newtonHom hπ hσπ hd).toAlgHom =
      toConv (newtonHom hπ hσπ hb).toAlgHom *
        toConv ((newtonHom hπ hσπ hc).comp f).toAlgHom := by
  have key := mapValue_newtonHom_mul_mapDomain_mul hπ hσπ hb hc hd hf hbc (AlgHom.id L _) 1
  simp only [AlgHom.mapValue_id, MonoidHom.id_apply, map_one, one_mul,
    BialgHom.mapDomain_toConv_toAlgHom] at key
  exact key.symm

attribute [local instance] Comodule.baseChange in
/-- **The Newton morphism commutes with a twisted-equivariant homomorphism.** Let `f : G' → G` be a
homomorphism of affine groups over `L` with `f = Ad(b) ∘ σ(f)`. Then `ν_b(u)` commutes with `f(g)`
for all points `u` of the slope protorus and `g` of `G'` with values in a commutative `L`-algebra.
-/
theorem commute_mapValue_newtonHom_mapDomain
    (hf : (f.scalarConj σ).comp (HopfAlgebra.pointConjugationBialgEquiv
      (AlgHom.baseChangePointsMulEquiv (K := L) b)).toBialgHom = f)
    {B : Type*} [CommSemiring B] [Algebra L B] (u : CoordinateRing L →ₐ[L] B)
    (g : WithConv (L ⊗[E] H' →ₐ[L] B)) :
    Commute (AlgHom.mapValue u (toConv (newtonHom hπ hσπ hb).toAlgHom))
      (BialgHom.mapDomain f g) := by
  -- `H'` is a representation of `G` through the trivial homomorphism `φ`, on which `b` acts as `1`.
  -- Its slope spaces are the weight spaces of `ν_b`, so it has a slope decomposition.
  have h1 : DirectSum.IsInternal ((Comodule.semilinearEndOfPoint H' (σ : L →ₐ[E] L)
      (1 : WithConv (H' →ₐ[E] L))).slopeSpace π) := by
    let φ : H' →ₐc[E] H := (Bialgebra.unitBialgHom E H).comp (Bialgebra.counitBialgHom E H')
    have hφ : BialgHom.mapDomain φ b = 1 := by
      refine WithConv.ext (AlgHom.ext fun x ↦ ?_)
      simp [φ, AlgHom.convOne_apply]
    let : Comodule E H H' := Comodule.Corestrict φ.toCoalgHom
    let : DecidableEq (Multiplicative ℚ) := Classical.decEq _
    have hw := (DiagonalizableGroup.isInternal_weightSpace (L ⊗[E] H')
      (newtonHom hπ hσπ hb).toCoalgHom).submodule_iSupIndep.comp ofAdd.injective
    have htop := Comodule.iSup_slopeSpace_semilinearEndOfPoint_eq_top_of_regular (V := H') hσπ
      hb.submodule_iSup_eq_top
    simp only [Function.comp_def, weightSpace_newtonHom] at hw
    rw [Comodule.semilinearEndOfPoint_corestrict, hφ] at hw htop
    exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hw htop
  have hν : toConv (newtonHom hπ hσπ h1).toAlgHom = 1 := by
    refine WithConv.ext (AlgHom.ext fun x ↦ ?_)
    simp [Bialgebra.unitBialgHom, Algebra.ofId_apply, AlgHom.convOne_apply]
  have key := mapValue_newtonHom_mul_mapDomain_mul hπ hσπ hb h1 hb hf
    (by simp only [map_one, one_mul]) u g
  rwa [hν, map_one, mul_one] at key

/-- If `f : G' → G` is a schematically dominant homomorphism of affine groups over `L`, that is, if
it is injective on coordinate rings, and `f = Ad(b) ∘ σ(f)`, then the Newton morphism `ν_b` is
central. This applies if `f` is an isomorphism. -/
theorem isCentralPoint_newtonHom_of_injective
    (hf : (f.scalarConj σ).comp (HopfAlgebra.pointConjugationBialgEquiv
      (AlgHom.baseChangePointsMulEquiv (K := L) b)).toBialgHom = f)
    (hinj : Function.Injective f) :
    HopfAlgebra.IsCentralPoint (R := L) (H := L ⊗[E] H)
      (toConv (newtonHom hπ hσπ hb).toAlgHom) :=
  HopfAlgebra.isCentralPoint_of_commute_mapDomain (R := L) (H := L ⊗[E] H) hinj
    (commute_mapValue_newtonHom_mapDomain hπ hσπ hb hf _ _)

end Newton

end TauCeti.SlopeProtorus

namespace TauCeti.MaxUnramifiedCompletion

universe u

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

section TwistedEquivariant

variable {H H' : Type u} [CommRing H] [HopfAlgebra E H] [CommRing H'] [HopfAlgebra E H']
  {f : Breve E ⊗[E] H →ₐc[Breve E] Breve E ⊗[E] H'} {b : WithConv (H →ₐ[E] Breve E)}

/-- **The Newton formula for a twisted-equivariant homomorphism.** Let `f : G' → G` be a
homomorphism of affine groups over `Breve E` with `f = Ad(b) ∘ σ(f)`. For `c ∈ G'(Breve E)` the
Newton morphism of `d = f(c) b` is `ν_d = ν_b f(ν_c)`. -/
theorem toConv_newtonHom_eq_mul {c : WithConv (H' →ₐ[E] Breve E)} {d : WithConv (H →ₐ[E] Breve E)}
    (hf : (f.scalarConj (frobenius E)).comp (HopfAlgebra.pointConjugationBialgEquiv
      (AlgHom.baseChangePointsMulEquiv (K := Breve E) b)).toBialgHom = f)
    (hbc : AlgHom.baseChangePointsMulEquiv (K := Breve E) d =
      BialgHom.mapDomain f (AlgHom.baseChangePointsMulEquiv (K := Breve E) c) *
        AlgHom.baseChangePointsMulEquiv (K := Breve E) b) :
    toConv (newtonHom d).toAlgHom =
      toConv (newtonHom b).toAlgHom * toConv ((newtonHom c).comp f).toAlgHom := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  rw [newtonHom_eq_of_irreducible b hπ, newtonHom_eq_of_irreducible c hπ,
    newtonHom_eq_of_irreducible d hπ]
  exact SlopeProtorus.toConv_newtonHom_eq_mul _ _ _ _ _ hf hbc

/-- If `f : G' → G` is a schematically dominant homomorphism of affine groups over `Breve E`, that
is, if it is injective on coordinate rings, and `f = Ad(b) ∘ σ(f)`, then the Newton morphism `ν_b`
is central. This applies if `f` is an isomorphism. -/
theorem isCentralPoint_newtonHom_of_injective
    (hf : (f.scalarConj (frobenius E)).comp (HopfAlgebra.pointConjugationBialgEquiv
      (AlgHom.baseChangePointsMulEquiv (K := Breve E) b)).toBialgHom = f)
    (hinj : Function.Injective f) :
    HopfAlgebra.IsCentralPoint (R := Breve E) (H := Breve E ⊗[E] H)
      (toConv (newtonHom b).toAlgHom) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  rw [newtonHom_eq_of_irreducible b hπ]
  exact SlopeProtorus.isCentralPoint_newtonHom_of_injective _ _ _ hf hinj

end TwistedEquivariant

section InnerTwist

variable {H H' : _root_.CommHopfAlgCat.{u} E}
  {e : baseChange (K := Breve E) H' ≅ baseChange (K := Breve E) H}
  {b : WithConv (H →ₐ[E] Breve E)}
  (h : e.hom.hom.scalarConj (frobenius E) =
    (e.hom ≫ (conjIso (equiv E H (Breve E) b)).hom).hom)

include h in
/-- The relation `σ(ψ) = ψ ∘ Ad(b)` in the form `ψ⁻¹ = Ad(b) ∘ σ(ψ⁻¹)`. -/
private theorem scalarConj_inv_comp :
    (e.inv.hom.scalarConj (frobenius E)).comp (HopfAlgebra.pointConjugationBialgEquiv
      (AlgHom.baseChangePointsMulEquiv (K := Breve E) b)).toBialgHom = e.inv.hom := by
  have hinv := congrArg _root_.CommHopfAlgCat.Hom.hom (conjIso_hom_comp_scalarConj_inv h)
  rwa [_root_.CommHopfAlgCat.hom_comp, conjIso_def, CommHopfAlgCat.innerConjugationIso_hom_hom,
    baseChangeEquiv_apply, MulEquiv.symm_apply_apply] at hinv

include h in
/-- If `σ(ψ) = ψ ∘ Ad(b)` for an isomorphism `ψ : G_{Breve E} ≅ G'_{Breve E}`, then the Newton
morphism `ν_b` is central. -/
theorem isCentralPoint_newtonHom_of_scalarConj_eq :
    HopfAlgebra.IsCentralPoint (R := Breve E) (H := Breve E ⊗[E] H)
      (toConv (newtonHom b).toAlgHom) :=
  isCentralPoint_newtonHom_of_injective (scalarConj_inv_comp h)
    (_root_.CommHopfAlgCat.ofIso e.symm).injective

include h in
/-- **The Newton morphism under an inner twist.** If `σ(ψ) = ψ ∘ Ad(b)` for an isomorphism
`ψ : G_{Breve E} ≅ G'_{Breve E}`, then `ν_{ψ⁻¹(c) b} = ν_b ψ⁻¹(ν_c)` for `c ∈ G'(Breve E)`. -/
theorem toConv_newtonHom_innerTwist (c : WithConv (H' →ₐ[E] Breve E)) :
    toConv (newtonHom ((equiv E H (Breve E)).symm (mapOver e.inv (equiv E H' (Breve E) c)) *
        b)).toAlgHom =
      toConv (newtonHom b).toAlgHom * toConv ((newtonHom c).comp
        (e.inv.hom : Breve E ⊗[E] H →ₐc[Breve E] Breve E ⊗[E] H')).toAlgHom :=
  toConv_newtonHom_eq_mul (scalarConj_inv_comp h) <| by
    have hc := baseChangeEquiv_mapOver e.inv (equiv E H' (Breve E) c)
    rw [baseChangeEquiv_apply, baseChangeEquiv_apply, MulEquiv.symm_apply_apply] at hc
    rw [map_mul, hc]

end InnerTwist

section Central

variable {H : Type u} [CommRing H] [HopfAlgebra E H] {b : WithConv (H →ₐ[E] Breve E)}

/-- **Translation by a central point**: if `b` is central, then `ν_{b c} = ν_b ν_c`. -/
theorem toConv_newtonHom_mul_of_isCentralPoint (hb : HopfAlgebra.IsCentralPoint b)
    (c : WithConv (H →ₐ[E] Breve E)) :
    toConv (newtonHom (b * c)).toAlgHom =
      toConv (newtonHom b).toAlgHom * toConv (newtonHom c).toAlgHom := by
  have h := toConv_newtonHom_innerTwist (scalarConj_refl_hom_of_isCentralPoint (H := .of E H) hb) c
  rw [Iso.refl_inv, mapOver_id, MonoidHom.id_apply, MulEquiv.symm_apply_apply,
    ← (hb.commute c).eq, hom_id_eq_bialgHom_id, BialgHom.comp_id] at h
  exact h

/-- For a commutative group `G`, for instance a torus, `b ↦ ν_b` is multiplicative. -/
theorem toConv_newtonHom_mul [Coalgebra.IsCocomm E H] (b c : WithConv (H →ₐ[E] Breve E)) :
    toConv (newtonHom (b * c)).toAlgHom =
      toConv (newtonHom b).toAlgHom * toConv (newtonHom c).toAlgHom :=
  toConv_newtonHom_mul_of_isCentralPoint (HopfAlgebra.isCentralPoint_of_isCocomm b) c

end Central

end TauCeti.MaxUnramifiedCompletion
