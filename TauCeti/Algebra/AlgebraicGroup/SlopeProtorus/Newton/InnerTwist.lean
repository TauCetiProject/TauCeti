/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Product
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.Existence
public import TauCeti.Algebra.Bialgebra.ScalarConjugation
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
import TauCeti.Algebra.AlgebraicGroup.BaseChange.ScalarConjugation
import TauCeti.Algebra.AlgebraicGroup.Hopf.Translation
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.BaseChange
import TauCeti.Algebra.Bialgebra.BaseChange
import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# The Newton morphism under an inner twist

Let `L/E` be a field extension with an automorphism `σ`, let `π ∈ L` be nonzero and fixed by `σ`,
and let `G` and `G'` be affine groups over `E`. Assume that the points over `L` of affine groups
over `E` have slope decompositions, so that their Newton morphisms are defined. Let `b ∈ G(L)`, and
let `f : G'_L → G_L` be a homomorphism over `L` with

`f = Ad(b) ∘ σ(f)`.

For example, `f` can be the inverse of an isomorphism `ψ : G_L ≅ G'_L` with `σ(ψ) = ψ ∘ Ad(b)`, as
for an inner twist of `G`. Then `f(σ(c)) = b σ(f(c)) b⁻¹` for `c ∈ G'(L)`, so `c ↦ f(c) b` carries
`σ`-conjugate elements of `G'(L)` to `σ`-conjugate elements of `G(L)`. This file computes the
Newton morphism of `f(c) b`:

`ν_{f(c) b} = ν_b · f(ν_c)`.

It also shows that `ν_b` commutes with the image of `f`. Hence `ν_b` is central if `f` is dominant,
in particular if `f` is an isomorphism.

## Implementation notes

Put `d = f(c) b`. The function `(x, y) ↦ z(x f(y))` on `G × G'`, for `z` a function on `G`, depends
on `z` in a way that intertwines the semilinear operators of `d` on the functions on `G_L` and of
`(b, c)` on the functions on `(G × G')_L` (`mulHom_semilinear`). So it preserves slopes, and the
values of `γ ν_b` at functions of a given slope (`mul_mapValue_newtonHom_apply`) give
`ν_b f(g ν_c) = f(g) ν_d` for every point `g` of `G'`. The two results are the cases `g = 1` and
`c = 1` of this identity.

## Main results

* `TauCeti.SlopeProtorus.toConv_newtonHom_eq_mul`,
  `TauCeti.MaxUnramifiedCompletion.toConv_newtonHom_eq_mul`: the formula for `ν_{f(c) b}`, for a
  general `L` and for the completed maximal unramified extension of a local field.
* `TauCeti.SlopeProtorus.commute_mapValue_newtonHom_mapDomain`: `ν_b` commutes with the image of
  `f`.
* `TauCeti.SlopeProtorus.isCentralPoint_newtonHom_of_injective`,
  `TauCeti.MaxUnramifiedCompletion.isCentralPoint_newtonHom_of_injective`: `ν_b` is central if `f`
  is dominant.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §5.
* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997).
-/

public section

open Multiplicative ValuativeRel WithConv TauCeti.Bialgebra.TensorProduct TauCeti.CommHopfAlgCat
open scoped TensorProduct

namespace TauCeti.SlopeProtorus

section Translation

variable {R A A' K : Type*} [CommSemiring R] [CommSemiring A] [HopfAlgebra R A] [CommSemiring A']
  [HopfAlgebra R A'] [CommSemiring K] [HopfAlgebra R K]

/-- In terms of points: right translation by `p`, followed by the homomorphism `φ`, is
`x ↦ φ(x) φ(p)`. -/
private theorem mapValue_rightTranslation (φ : A →ₐc[R] K) (p : WithConv (K →ₐ[R] R)) :
    AlgHom.mapValue (HopfAlgebra.rightTranslationAlgHom p) (toConv φ.toAlgHom) =
      toConv φ.toAlgHom * AlgHom.mapValue (Algebra.ofId R K) (BialgHom.mapDomain φ p) := by
  rw [← HopfAlgebra.comp_rightTranslationAlgHom, AlgHom.mapValue_apply, ofConv_toConv,
    φ.comp_rightTranslationAlgHom]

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
  rw [← BialgHom.mapDomain_toConv_toAlgHom, ← BialgHom.mapDomain_toConv_toAlgHom, map_mul,
    ← BialgHom.mapDomain_mapValue_apply, mapValue_rightTranslation, mapValue_rightTranslation,
    mul_assoc, h, map_mul, map_mul, BialgHom.mapDomain_mapValue_apply]
  simp only [mul_assoc]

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
  have hφ {C : Type _} [CommSemiring C] [HopfAlgebra R C] (s : C →ₐc[R] K) :
      AlgHom.mapValue φ.ofConv (toConv s.toAlgHom) = BialgHom.mapDomain s φ := by
    rw [AlgHom.mapValue_apply, BialgHom.mapDomain_apply, ofConv_toConv]
  rw [hφ, hφ, BialgHom.mapDomain_comp, MonoidHom.comp_apply, AlgHom.mapValue_apply] at h
  exact DFunLike.congr_fun (toConv_injective h) x

/-- If the product of points `γ φ` differs from `γ` by the factor `c` at `x(y f(z))`, and the first
component of `γ` is trivial, then the points `l(φ) f(r(γ) r(φ))` and `f(r(γ))` differ by the factor
`c` at `x`. -/
private theorem mapDomain_mul_mapDomain_mul_mapDomain_apply {B : Type*} [CommSemiring B]
    [Algebra R B] {l : A →ₐc[R] K} {r : A' →ₐc[R] K} (f : A →ₐc[R] A') {γ : WithConv (K →ₐ[R] B)}
    (hl : BialgHom.mapDomain l γ = 1) (φ : WithConv (K →ₐ[R] B)) {x : A} {c : B}
    (h : (γ * φ).ofConv ((toConv l.toAlgHom * toConv (r.comp f).toAlgHom).ofConv x) =
      γ.ofConv ((toConv l.toAlgHom * toConv (r.comp f).toAlgHom).ofConv x) * c) :
    (BialgHom.mapDomain l φ *
        BialgHom.mapDomain f (BialgHom.mapDomain r γ * BialgHom.mapDomain r φ)).ofConv x =
      (BialgHom.mapDomain f (BialgHom.mapDomain r γ)).ofConv x * c := by
  rwa [mapDomain_mul_mapDomain_comp_apply, mapDomain_mul_mapDomain_comp_apply, map_mul, map_mul, hl,
    one_mul, one_mul] at h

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

/-- The semilinear operator of `b` on functions is the action of `σ` followed by right translation
by `b`. -/
private theorem semilinearEndOfPoint_eq {K : Type u} [CommRing K] [HopfAlgebra E K]
    (b : WithConv (K →ₐ[E] L)) (y : L ⊗[E] K) :
    Comodule.semilinearEndOfPoint K (σ : L →ₐ[E] L) b y =
      HopfAlgebra.rightTranslationAlgHom (AlgHom.baseChangePointsMulEquiv (K := L) b) (σ • y) := by
  rw [Comodule.semilinearEndOfPoint_apply, ScalarAut.rTensor_toLinearMap_eq_smul,
    HopfAlgebra.rightTranslationAlgHom_baseChangePointsMulEquiv]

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
  rw [semilinearEndOfPoint_eq, semilinearEndOfPoint_eq]
  refine h.trans (congrArg _ ?_)
  trans (mulHom H H' f).scalarConj σ (σ • y)
  · rw [scalarConj_mulHom]
    rfl
  · rw [AlgHom.scalarConj_apply]
    exact congrArg (fun z ↦ σ • mulHom H H' f z) (inv_smul_smul σ y)

section Newton

variable {π : L} (hπ : π ≠ 0) (hσπ : (σ : L →ₐ[E] L) π = π)
  (h : ∀ (K : Type u) [CommRing K] [HopfAlgebra E K] (b : WithConv (K →ₐ[E] L)),
    DirectSum.IsInternal ((Comodule.semilinearEndOfPoint K (σ : L →ₐ[E] L) b).slopeSpace π))
  {f : L ⊗[E] H →ₐc[L] L ⊗[E] H'} {b d : WithConv (H →ₐ[E] L)} {c : WithConv (H' →ₐ[E] L)}

/-- **The common form of the two results**: `ν_b(u) f(g ν_c(u)) = f(g) ν_d(u)`, for `d = f(c) b` and
points `u` of the slope protorus and `g` of `G'` with values in `B`. -/
private theorem mapValue_newtonHom_mul_mapDomain_mul
    (hf : (f.scalarConj σ).comp (HopfAlgebra.pointConjugationBialgEquiv
      (AlgHom.baseChangePointsMulEquiv (K := L) b)).toBialgHom = f)
    (hd : AlgHom.baseChangePointsMulEquiv (K := L) d =
      BialgHom.mapDomain f (AlgHom.baseChangePointsMulEquiv (K := L) c) *
        AlgHom.baseChangePointsMulEquiv (K := L) b)
    {B : Type*} [CommSemiring B] [Algebra L B] (u : CoordinateRing L →ₐ[L] B)
    (g : WithConv (L ⊗[E] H' →ₐ[L] B)) :
    AlgHom.mapValue u (toConv (newtonHom hπ hσπ (h H b)).toAlgHom) *
        BialgHom.mapDomain f
          (g * AlgHom.mapValue u (toConv (newtonHom hπ hσπ (h H' c)).toAlgHom)) =
      BialgHom.mapDomain f g *
        AlgHom.mapValue u (toConv (newtonHom hπ hσπ (h H d)).toAlgHom) := by
  -- Write `b` and `c` as the components of a point `p` of `G × G'`.
  obtain ⟨p, hp⟩ := AffineGroup.Product.pointsMulEquiv.surjective (b, c)
  rw [AffineGroup.Product.pointsMulEquiv_apply, Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  -- The point `γ = (1, g)` of `G × G'`.
  let γ : WithConv (L ⊗[E] (H ⊗[E] H') →ₐ[L] B) := toConv <| g.ofConv.comp
    (Algebra.TensorProduct.map (AlgHom.id L L)
      (projectRight (R := E) (H₁ := H) (H₂ := H')).toAlgHom)
  let _ : Algebra E B := Algebra.compHom B (algebraMap E L)
  have : IsScalarTower E L B := .of_algebraMap_eq fun _ ↦ rfl
  have hγl : BialgHom.mapDomain (R := L) (H₂ := L ⊗[E] (H ⊗[E] H')) (left E L H H') γ = 1 := by
    refine WithConv.ext (Algebra.TensorProduct.ext' fun a y ↦ ?_)
    simpa [γ, TensorProduct.smul_tmul'] using g.ofConv.commutes (Coalgebra.counit (R := E) y • a)
  have hγr : BialgHom.mapDomain (R := L) (H₂ := L ⊗[E] (H ⊗[E] H')) (right E L H H') γ = g := by
    refine WithConv.ext (Algebra.TensorProduct.ext' fun a y ↦ ?_)
    simp [γ]
  have hν {C : Type u} [CommRing C] [HopfAlgebra E C] (i : C →ₐc[E] H ⊗[E] H') :
      BialgHom.mapDomain (R := L) (H₂ := L ⊗[E] (H ⊗[E] H'))
          (Bialgebra.TensorProduct.map (BialgHom.id L L) i)
          (AlgHom.mapValue u (toConv (newtonHom hπ hσπ (h _ p)).toAlgHom)) =
        AlgHom.mapValue u (toConv (newtonHom hπ hσπ (h C (BialgHom.mapDomain i p))).toAlgHom) := by
    rw [BialgHom.mapDomain_mapValue_apply, BialgHom.mapDomain_toConv_toAlgHom,
      newtonHom_comp_map hπ hσπ (h _ p) i (h C _)]
  -- Compare the values at the functions `x` of slope `q` for `d`.
  refine WithConv.ext (Submodule.hom_ext_of_iSup_eq_top (h H d).submodule_iSup_eq_top
    fun q x hx ↦ ?_)
  have hx' : mulHom H H' f x ∈
      (Comodule.semilinearEndOfPoint (H ⊗[E] H') (σ : L →ₐ[E] L) p).slopeSpace π q :=
    LinearMap.map_mem_slopeSpace (mulHom H H' f).toLinearMap (mulHom_semilinear hf hd) hx
  have key := mapDomain_mul_mapDomain_mul_mapDomain_apply (R := L) (K := L ⊗[E] (H ⊗[E] H')) f hγl _
    (mul_mapValue_newtonHom_apply hπ hσπ (h _ p) γ u hx')
  rw [hγr, hν, hν] at key
  exact key.trans (mul_mapValue_newtonHom_apply hπ hσπ (h H d) _ u hx).symm

/-- **The Newton formula for a twisted-equivariant homomorphism.** Let `f : G' → G` be a
homomorphism of affine groups over `L` with `f = Ad(b) ∘ σ(f)`. For `c ∈ G'(L)` the Newton morphism
of `d = f(c) b` is `ν_d = ν_b f(ν_c)`. The hypothesis `h` says that every point over `L` of an
affine group over `E` has a slope decomposition. -/
theorem toConv_newtonHom_eq_mul
    (hf : (f.scalarConj σ).comp (HopfAlgebra.pointConjugationBialgEquiv
      (AlgHom.baseChangePointsMulEquiv (K := L) b)).toBialgHom = f)
    (hd : AlgHom.baseChangePointsMulEquiv (K := L) d =
      BialgHom.mapDomain f (AlgHom.baseChangePointsMulEquiv (K := L) c) *
        AlgHom.baseChangePointsMulEquiv (K := L) b) :
    toConv (newtonHom hπ hσπ (h H d)).toAlgHom =
      toConv (newtonHom hπ hσπ (h H b)).toAlgHom *
        toConv ((newtonHom hπ hσπ (h H' c)).comp f).toAlgHom := by
  have key := mapValue_newtonHom_mul_mapDomain_mul hπ hσπ h hf hd (AlgHom.id L _) 1
  rw [AlgHom.mapValue_id, map_one, one_mul, one_mul, MonoidHom.id_apply, MonoidHom.id_apply,
    AlgHom.mapValue_id, MonoidHom.id_apply, BialgHom.mapDomain_toConv_toAlgHom] at key
  exact key.symm

/-- **The Newton morphism commutes with a twisted-equivariant homomorphism.** Let `f : G' → G` be a
homomorphism of affine groups over `L` with `f = Ad(b) ∘ σ(f)`. Then `ν_b(u)` commutes with `f(g)`
for all points `u` of the slope protorus and `g` of `G'` with values in a commutative `L`-algebra.
-/
theorem commute_mapValue_newtonHom_mapDomain
    (hf : (f.scalarConj σ).comp (HopfAlgebra.pointConjugationBialgEquiv
      (AlgHom.baseChangePointsMulEquiv (K := L) b)).toBialgHom = f)
    {B : Type*} [CommSemiring B] [Algebra L B] (u : CoordinateRing L →ₐ[L] B)
    (g : WithConv (L ⊗[E] H' →ₐ[L] B)) :
    Commute (AlgHom.mapValue u (toConv (newtonHom hπ hσπ (h H b)).toAlgHom))
      (BialgHom.mapDomain f g) := by
  have key := mapValue_newtonHom_mul_mapDomain_mul hπ hσπ h (d := b) (c := 1) hf
    (by rw [map_one, map_one, one_mul]) u g
  have hν : toConv (newtonHom hπ hσπ (h H' 1)).toAlgHom = 1 := by
    refine WithConv.ext (AlgHom.ext fun x ↦ ?_)
    simp [Bialgebra.unitBialgHom, Algebra.ofId_apply, AlgHom.convOne_apply]
  rwa [hν, map_one, mul_one] at key

/-- If `f : G' → G` is a dominant homomorphism of affine groups over `L` with `f = Ad(b) ∘ σ(f)`,
for instance an isomorphism, then the Newton morphism `ν_b` is central. -/
theorem isCentralPoint_newtonHom_of_injective
    (hf : (f.scalarConj σ).comp (HopfAlgebra.pointConjugationBialgEquiv
      (AlgHom.baseChangePointsMulEquiv (K := L) b)).toBialgHom = f)
    (hinj : Function.Injective f) :
    HopfAlgebra.IsCentralPoint (R := L) (H := L ⊗[E] H)
      (toConv (newtonHom hπ hσπ (h H b)).toAlgHom) :=
  HopfAlgebra.isCentralPoint_of_commute_mapDomain (R := L) (H := L ⊗[E] H) hinj
    (commute_mapValue_newtonHom_mapDomain hπ hσπ h hf _ _)

end Newton

end TauCeti.SlopeProtorus

namespace TauCeti.MaxUnramifiedCompletion

universe u

variable {E H H' : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [CommRing H] [HopfAlgebra E H] [CommRing H'] [HopfAlgebra E H']
  {f : Breve E ⊗[E] H →ₐc[Breve E] Breve E ⊗[E] H'} {b : WithConv (H →ₐ[E] Breve E)}

/-- The group of points of `G_{Breve E}`. This is the general instance
`AlgHom.convGroupOfSemiring`, which instance search does not find: the two algebra structures on
`Breve E ⊗[E] H` agree only after unfolding the field structure of the completion `Breve E`. -/
noncomputable scoped instance instGroupPointsBaseChange (B : Type*) [CommSemiring B]
    [Algebra (Breve E) B] : Group (WithConv (Breve E ⊗[E] H →ₐ[Breve E] B)) :=
  AlgHom.convGroupOfSemiring (R := Breve E) (H := Breve E ⊗[E] H)

/-- **The Newton formula for a twisted-equivariant homomorphism.** Let `f : G' → G` be a
homomorphism of affine groups over `Breve E` with `f = Ad(b) ∘ σ(f)`. For `c ∈ G'(Breve E)` the
Newton morphism of `d = f(c) b` is `ν_d = ν_b f(ν_c)`. -/
theorem toConv_newtonHom_eq_mul {c : WithConv (H' →ₐ[E] Breve E)} {d : WithConv (H →ₐ[E] Breve E)}
    (hf : (f.scalarConj (frobenius E)).comp (HopfAlgebra.pointConjugationBialgEquiv
      (AlgHom.baseChangePointsMulEquiv (K := Breve E) b)).toBialgHom = f)
    (hd : AlgHom.baseChangePointsMulEquiv (K := Breve E) d =
      BialgHom.mapDomain f (AlgHom.baseChangePointsMulEquiv (K := Breve E) c) *
        AlgHom.baseChangePointsMulEquiv (K := Breve E) b) :
    toConv (newtonHom d).toAlgHom =
      toConv (newtonHom b).toAlgHom * toConv ((newtonHom c).comp f).toAlgHom := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  rw [newtonHom_eq_of_irreducible b hπ, newtonHom_eq_of_irreducible c hπ,
    newtonHom_eq_of_irreducible d hπ]
  have h (K : Type u) [CommRing K] [HopfAlgebra E K] (b : WithConv (K →ₐ[E] Breve E)) :=
    isInternal_slopeSpace_semilinearEndOfPoint hπ K b
  exact SlopeProtorus.toConv_newtonHom_eq_mul _ _ h hf hd

/-- If `f : G' → G` is a dominant homomorphism of affine groups over `Breve E` with
`f = Ad(b) ∘ σ(f)`, for instance an isomorphism, then the Newton morphism `ν_b` is central. -/
theorem isCentralPoint_newtonHom_of_injective
    (hf : (f.scalarConj (frobenius E)).comp (HopfAlgebra.pointConjugationBialgEquiv
      (AlgHom.baseChangePointsMulEquiv (K := Breve E) b)).toBialgHom = f)
    (hinj : Function.Injective f) :
    HopfAlgebra.IsCentralPoint (R := Breve E) (H := Breve E ⊗[E] H)
      (toConv (newtonHom b).toAlgHom) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  rw [newtonHom_eq_of_irreducible b hπ]
  have h (K : Type u) [CommRing K] [HopfAlgebra E K] (b : WithConv (K →ₐ[E] Breve E)) :=
    isInternal_slopeSpace_semilinearEndOfPoint hπ K b
  exact SlopeProtorus.isCentralPoint_newtonHom_of_injective _ _ h hf hinj

end TauCeti.MaxUnramifiedCompletion
