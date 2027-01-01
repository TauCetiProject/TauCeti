/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Scale
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.RootVector
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Weyl
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.AdjointWeight
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Differential

/-!
# Rescaling a system of root groups

Let `T` be a split maximal torus of an affine group `G` of finite type over a commutative ring `R`,
and let `x_i : 𝔾ₐ → G` be a system of root groups for `T` and a root datum `P`
(`TauCeti.SplitMaximalTorus.RootGroups`). If `c_i` are units of `R` with `c_{-i} = c_i⁻¹`, then the
homomorphisms `a ↦ x_i(c_i a)` are again a system of root groups for `T` and `P`. This file shows
that there are no others, if `P` is reduced and the cotangent space of `G` at the identity is
projective: the systems of root groups for `T` and `P` are permuted simply transitively by these
families of units. In particular a system of root groups is determined by its root vectors.

The reason is that every homomorphism `𝔾ₐ → G` on which `T` acts through the root `α_i` is
`a ↦ x_i(c a)` for a unique `c` in `R`. This holds in every characteristic: such a homomorphism is
determined by its differential, because the multiples `n α_i` with `n ≥ 2` are not weights of `T` on
`Lie G`.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootGroups.rescale`: the root groups `a ↦ x_i(c_i a)`.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.existsUnique_eq_scaleBialgHom_comp_rootHom`: **uniqueness
  of root groups**, for homomorphisms `𝔾ₐ → G` on which `T` acts through a root.
* `TauCeti.SplitMaximalTorus.RootGroups.existsUnique_rescale_eq`: two systems of root groups for the
  same torus and root datum differ by a unique family of units.
* `TauCeti.SplitMaximalTorus.RootGroups.rootHom_eq_iff_rootVector_eq` and
  `TauCeti.SplitMaximalTorus.RootGroups.ext_rootVector`: a root group, and a system of root groups,
  is determined by its root vectors.
* `TauCeti.SplitMaximalTorus.RootGroups.rootHom_opposite_comp_eq` and
  `TauCeti.SplitMaximalTorus.RootGroups.mapDomain_weylElement`: a homomorphism of groups which maps
  `x_i` and the coroot `α_i^∨` to a scaled root group and its coroot does the same for `x_{-i}`,
  with the inverse scalar, and for the Weyl elements.
* `TauCeti.SplitMaximalTorus.RootGroups.rescale_weylElement`: the Weyl elements of the rescaled
  system.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, Théorème 1.1 and
  Notations 1.3.
* B. Conrad, *Reductive group schemes*, Theorem 4.1.4.
-/

public section

open CategoryTheory TauCeti.AdditiveGroup WithConv
open scoped TensorProduct

universe u v w

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}
variable {ι : Type v} {Y : Type w} [AddCommGroup Y]
variable {T : SplitMaximalTorus R H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}

/-- Rescaling a homomorphism `𝔾ₐ → G` by a unit does not make the image of its differential
smaller. -/
private theorem range_dualCotangentMap_le_scale {H : Type*} [CommRing H] [Bialgebra R H] (c : Rˣ)
    (x : H →ₐc[R] SymmetricAlgebra R R) : LinearMap.range (Derivation.dualCotangentMap x) ≤
      LinearMap.range (Derivation.dualCotangentMap ((scaleBialgHom (c : R)).comp x)) := by
  have h : x = (scaleBialgHom (↑c⁻¹ : R)).comp ((scaleBialgHom (c : R)).comp x) := by
    rw [← BialgHom.comp_assoc, scaleBialgHom_comp_scaleBialgHom, Units.inv_mul, scaleBialgHom_one,
      BialgHom.id_comp]
  conv_lhs => rw [h, Derivation.dualCotangentMap_comp]
  exact LinearMap.range_comp_le_range (Derivation.dualCotangentMap (scaleBialgHom (↑c⁻¹ : R)))
    (Derivation.dualCotangentMap ((scaleBialgHom (c : R)).comp x))

section Opposite

variable (D : T.RootGroups P) (i : ι) (c : Rˣ)

/-- For a unit `c`, the homomorphisms `a ↦ x_i(c a)` and `b ↦ x_{-i}(c⁻¹ b)` satisfy the relation of
`SL₂` with the coroot `α_i^∨`, like `x_i` and `x_{-i}`. -/
theorem hasOppositeRootRelation_scale (A : Type*) [CommRing A] [Algebra R A] :
    ((scaleBialgHom (c : R)).comp (D.rootHom i).hom).HasOppositeRootRelation
      ((scaleBialgHom (↑c⁻¹ : R)).comp (D.rootHom (P.reflectionPerm i i)).hom)
      (T.cocharacter P (P.coroot i)) (1 : A) := by
  refine BialgHom.hasOppositeRootRelation_one_iff.mpr fun a b u hu ↦ ?_
  simp only [mapDomain_scaleBialgHom_comp, mul_left_comm _ (↑u⁻¹ : A)]
  refine BialgHom.hasOppositeRootRelation_one_iff.mp (D.hasOppositeRootRelation i A) _ _ u ?_
  rw [hu, mul_mul_mul_comm, ← map_mul, Units.mul_inv, map_one, one_mul]

variable {i c}

/-- **Homomorphisms on opposite root groups.** Let `φ : G → G'` be a homomorphism of groups with
root groups `x_i` and `x'_k`, such that `φ ∘ α_i^∨ = α'_k^∨` and `φ(x_i(a)) = x'_k(c a)` for a unit
`c`. Then `φ(x_{-i}(a)) = x'_{-k}(c⁻¹ a)`. Here `φ` is given by `f` on coordinate rings. -/
theorem rootHom_opposite_comp_eq {L : CommHopfAlgCat.{u} R} [Algebra.FiniteType R L] {r' : ℕ}
    {ι' Y' : Type*} [AddCommGroup Y'] {T' : SplitMaximalTorus R L r'}
    {Q : RootDatum ι' (ULift.{u} (Fin r') →₀ ℤ) Y'} (D' : T'.RootGroups Q) {k : ι'}
    {f : L →ₐc[R] H}
    (hl : (T.cocharacter P (P.coroot i)).comp f = T'.cocharacter Q (Q.coroot k))
    (hx : (D.rootHom i).hom.comp f = (scaleBialgHom (c : R)).comp (D'.rootHom k).hom) :
    (D.rootHom (P.reflectionPerm i i)).hom.comp f =
      (scaleBialgHom (↑c⁻¹ : R)).comp (D'.rootHom (Q.reflectionPerm k k)).hom := by
  have h := (D.hasOppositeRootRelation i (LaurentPolynomial R)).comp f
  rw [hl, hx] at h
  exact BialgHom.HasOppositeRootRelation.right_unique (a := 1) (by simpa using h)
    (by simpa using D'.hasOppositeRootRelation_scale k c (LaurentPolynomial R))

/-- **Homomorphisms on Weyl elements.** Under the hypotheses of `rootHom_opposite_comp_eq`, the
homomorphism `φ` sends the Weyl element `n_i(u)` to `n'_k(c u)`. -/
theorem mapDomain_weylElement {L : CommHopfAlgCat.{u} R} [Algebra.FiniteType R L] {r' : ℕ}
    {ι' Y' : Type*} [AddCommGroup Y'] {T' : SplitMaximalTorus R L r'}
    {Q : RootDatum ι' (ULift.{u} (Fin r') →₀ ℤ) Y'} (D' : T'.RootGroups Q) {k : ι'}
    {f : L →ₐc[R] H}
    (hl : (T.cocharacter P (P.coroot i)).comp f = T'.cocharacter Q (Q.coroot k))
    (hx : (D.rootHom i).hom.comp f = (scaleBialgHom (c : R)).comp (D'.rootHom k).hom)
    {A : Type*} [CommRing A] [Algebra R A] (u : Aˣ) :
    f.mapDomain (D.weylElement i u) =
      D'.weylElement k (Units.map (algebraMap R A : R →* A) c * u) := by
  have hy := D.rootHom_opposite_comp_eq D' hl hx
  simp only [weylElement_def, map_mul, rootPoints_ofAdd, ← MonoidHom.comp_apply,
    ← BialgHom.mapDomain_comp, hx, hy]
  simp only [mapDomain_scaleBialgHom_comp, mul_neg, mul_inv, Units.val_mul, ← map_inv,
    Units.coe_map, MonoidHom.coe_ofClass]

end Opposite

section Rescale

variable (D : T.RootGroups P) (c : ι → Rˣ) (hc : ∀ i, c (P.reflectionPerm i i) = (c i)⁻¹)

/-- **Rescaling a system of root groups** by units `c_i` with `c_{-i} = c_i⁻¹`: the root groups
`a ↦ x_i(c_i a)`. The condition on `c` is what the relation of `SL₂` between opposite root groups
requires. -/
noncomputable def rescale : T.RootGroups P where
  rootHom i := CommHopfAlgCat.ofHom ((scaleBialgHom (c i : R)).comp (D.rootHom i).hom)
  rootHom_surjective i := (scaleBialgHom_surjective (c i).isUnit).comp (D.rootHom_surjective i)
  hasConjugationWeight i := (D.hasConjugationWeight i).scale _
  range_sup_iSup_range_eq_top := top_le_iff.mp <| D.range_sup_iSup_range_eq_top.ge.trans <|
    sup_le_sup_left (iSup_mono fun i ↦ range_dualCotangentMap_le_scale (c i) _) _
  mapDomain_mul_opposite i A _ _ a b u hu := by
    rw [hc, corootPoints_def]
    exact BialgHom.hasOppositeRootRelation_one_iff.mp (D.hasOppositeRootRelation_scale i (c i) A)
      a b u hu

/-- The root groups of the rescaled system, on coordinate rings. -/
@[simp]
theorem hom_rescale_rootHom (i : ι) :
    ((D.rescale c hc).rootHom i).hom = (scaleBialgHom (c i : R)).comp (D.rootHom i).hom :=
  (rfl)

variable {A : Type*} [CommRing A] [Algebra R A]

/-- On points, the root groups of the rescaled system are `a ↦ x_i(c_i a)`. -/
@[simp]
theorem rescale_rootPoints (i : ι) (a : A) :
    (D.rescale c hc).rootPoints i (.ofAdd a) =
      D.rootPoints i (.ofAdd (algebraMap R A (c i) * a)) := by
  rw [rootPoints_ofAdd, hom_rescale_rootHom, mapDomain_scaleBialgHom_comp, rootPoints_ofAdd]

/-- The Weyl elements of the rescaled system: `n_i(u)` is replaced by `n_i(c_i u)`. -/
@[simp]
theorem rescale_weylElement (i : ι) (u : Aˣ) :
    (D.rescale c hc).weylElement i u =
      D.weylElement i (Units.map (algebraMap R A : R →* A) (c i) * u) := by
  simp only [weylElement_def, rescale_rootPoints, hc, mul_neg, mul_inv, Units.val_mul, ← map_inv,
    Units.coe_map, MonoidHom.coe_ofClass]

end Rescale

/-- **Systems of root groups are equal if their root groups agree on points** with values in the
algebras in the universe of `R`. -/
theorem ext_rootPoints {D D' : T.RootGroups P}
    (h : ∀ (i : ι) (A : Type u) [CommRing A] [Algebra R A] (a : A),
      D.rootPoints i (.ofAdd a) = D'.rootPoints i (.ofAdd a)) : D = D' := by
  ext i : 2
  refine CommHopfAlgCat.hom_ext ?_
  have := BialgHom.eq_scaleBialgHom_comp_iff (x := (D'.rootHom i).hom) (y := (D.rootHom i).hom)
    (c := 1)
  rw [scaleBialgHom_one, BialgHom.id_comp] at this
  exact this.mpr fun A _ _ a ↦ by simpa [rootPoints_ofAdd] using h i A a

/-- Rescaling by the trivial family changes nothing. -/
@[simp]
theorem rescale_one (D : T.RootGroups P) : D.rescale 1 (by simp) = D :=
  ext_rootPoints fun i A _ _ a ↦ by simp

/-- Rescaling by `c` and then by `d` is rescaling by `c d`. -/
@[simp]
theorem rescale_rescale (D : T.RootGroups P) (c d : ι → Rˣ)
    (hc : ∀ i, c (P.reflectionPerm i i) = (c i)⁻¹) (hd : ∀ i, d (P.reflectionPerm i i) = (d i)⁻¹) :
    (D.rescale c hc).rescale d hd = D.rescale (c * d) fun i ↦ by
      rw [Pi.mul_apply, Pi.mul_apply, hc, hd, mul_inv] :=
  ext_rootPoints fun i A _ _ a ↦ by simp [mul_assoc]

section Unique

variable (D : T.RootGroups P)

/-- The scalar `c` is determined by the homomorphism `a ↦ x_i(c a)`. -/
theorem scaleBialgHom_comp_rootHom_injective (i : ι) :
    Function.Injective fun c : R ↦ (scaleBialgHom c).comp (D.rootHom i).hom := fun c d h ↦ by
  have h := (BialgHom.eq_scaleBialgHom_comp_iff.mp h) R 1
  rw [mapDomain_scaleBialgHom_comp, ← rootPoints_ofAdd, ← rootPoints_ofAdd] at h
  simpa using Multiplicative.ofAdd.injective (D.rootPoints_injective i h)

variable [Module.Projective R (Bialgebra.CotangentSpace R H)] [P.IsReduced]

/-- **Uniqueness of root groups.** Let the root datum be reduced and let the cotangent space of `G`
at the identity be projective. Then every homomorphism `x : 𝔾ₐ → G` on which `T` acts through the
root `α_i` is `a ↦ x_i(c a)` for a unique `c` in the base ring. -/
theorem existsUnique_eq_scaleBialgHom_comp_rootHom {i : ι} {x : H →ₐc[R] SymmetricAlgebra R R}
    (hx : x.HasConjugationWeight T.coordinateMap.hom (.ofAdd (P.root i))) :
    ∃! c : R, x = (scaleBialgHom c).comp (D.rootHom i).hom := by
  refine existsUnique_of_exists_of_unique ?_ fun c d hc hd ↦
    D.scaleBialgHom_comp_rootHom_injective i (hc.symm.trans hd)
  -- The differential of `x` maps the unit tangent vector to a multiple `c X_i` of the root vector.
  obtain ⟨c, hcx⟩ := (D.rootSpaceEquiv i).surjective
    ⟨_, hx.range_dualCotangentMap_le ⟨Derivation.cotangentLinearEquiv.symm
      (gaTangentLinearEquiv.symm (1 : R)), rfl⟩⟩
  refine ⟨c, hx.eq_of_coeff_one ((D.hasConjugationWeight i).scale c)
    (fun n hn ↦ D.adjointWeightSpace_ofAdd_root_pow_eq_bot i hn) fun a ↦ ?_⟩
  -- Multiplication by `c` on `𝔾ₐ` multiplies linear coefficients by `c`.
  have hscale : coeff R 1 ∘ₗ (scaleBialgHom c : SymmetricAlgebra R R →ₗ[R] SymmetricAlgebra R R) =
      c • coeff R 1 := (monomialBasis R).ext fun m ↦ by
    have hι : SymmetricAlgebra.ι R R c = c • SymmetricAlgebra.ι R R 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    obtain rfl | hm := eq_or_ne m 1 <;> simp [*, smul_pow]
  have h := LinearMap.congr_fun (congrArg Subtype.val hcx) (Bialgebra.cotangentMap R H a)
  rw [rootSpaceEquiv_apply_cotangentMap, Derivation.dualCotangentMap_apply_cotangentMap,
    cotangentLinearEquiv_symm_gaTangentLinearEquiv_symm_apply_cotangentMap] at h
  have hs := LinearMap.congr_fun hscale ((D.rootHom i).hom a)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul, mul_one] at h hs
  rw [← h, mul_comm]
  exact hs.symm

/-- **Two systems of root groups for the same torus and root datum differ by a unique family of
units.** The root datum is reduced and the cotangent space of `G` at the identity is projective. -/
theorem existsUnique_rescale_eq (D' : T.RootGroups P) :
    ∃! c : ι → Rˣ, ∃ hc, D.rescale c hc = D' := by
  choose c hc using fun i ↦
    (D.existsUnique_eq_scaleBialgHom_comp_rootHom (D'.hasConjugationWeight i)).exists
  choose d hd using fun i ↦
    (D'.existsUnique_eq_scaleBialgHom_comp_rootHom (D.hasConjugationWeight i)).exists
  -- The scalars `c_i` and `d_i` are inverse to each other.
  have hdc (i : ι) : d i * c i = 1 := D.scaleBialgHom_comp_rootHom_injective i <| by
    dsimp only
    rw [← scaleBialgHom_comp_scaleBialgHom, BialgHom.comp_assoc, ← hc, ← hd, scaleBialgHom_one,
      BialgHom.id_comp]
  have hcd (i : ι) : c i * d i = 1 := (mul_comm _ _).trans (hdc i)
  lift c to ι → Rˣ using fun i ↦ .of_mul_eq_one (d i) (hcd i)
  refine ⟨c, ⟨fun i ↦ ?_, ?_⟩, fun e ⟨he, heD⟩ ↦ funext fun i ↦ Units.ext ?_⟩
  · have h := D'.rootHom_opposite_comp_eq D (i := i) (f := .id R H) (BialgHom.comp_id _)
      ((BialgHom.comp_id _).trans (hc i))
    exact Units.ext <| D.scaleBialgHom_comp_rootHom_injective _ <|
      (hc _).symm.trans ((BialgHom.comp_id _).symm.trans h)
  · ext i : 2
    exact CommHopfAlgCat.hom_ext ((D.hom_rescale_rootHom c _ i).trans (hc i).symm)
  · refine D.scaleBialgHom_comp_rootHom_injective i ?_
    dsimp only
    rw [← hc, ← heD, hom_rescale_rootHom]

/-- **A root group is determined by its root vector**, in every characteristic: two systems of root
groups for the same torus and root datum have the same root group for `α_i` if and only if they have
the same root vector `X_i`. -/
theorem rootHom_eq_iff_rootVector_eq {D D' : T.RootGroups P} {i : ι} :
    D.rootHom i = D'.rootHom i ↔ D.rootVector i = D'.rootVector i := by
  refine ⟨fun h ↦ by rw [rootVector_def, rootVector_def, h], fun h ↦ CommHopfAlgCat.hom_ext <|
    (D.hasConjugationWeight i).eq_of_coeff_one (D'.hasConjugationWeight i)
      (fun n hn ↦ D.adjointWeightSpace_ofAdd_root_pow_eq_bot i hn) fun a ↦ ?_⟩
  rw [← cotangentLinearEquiv_symm_rootVector_apply_cotangentMap, h,
    cotangentLinearEquiv_symm_rootVector_apply_cotangentMap]

/-- **A system of root groups is determined by its root vectors**, in every characteristic. -/
theorem ext_rootVector {D D' : T.RootGroups P} (h : ∀ i, D.rootVector i = D'.rootVector i) :
    D = D' :=
  RootGroups.ext (funext fun i ↦ rootHom_eq_iff_rootVector_eq.mpr (h i))

end Unique

end TauCeti.SplitMaximalTorus.RootGroups
