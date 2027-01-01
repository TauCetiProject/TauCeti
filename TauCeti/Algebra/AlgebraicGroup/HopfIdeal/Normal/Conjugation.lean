/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Linearity
public import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.Algebra.AlgebraicGroup.Hopf.PointConjugation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Basic
public import TauCeti.Algebra.Group.Subgroup.Normalizer
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation

/-!
# Conjugation on a normal closed subgroup

Let `H` be a commutative Hopf algebra over a commutative ring `R`, the coordinate ring of an
affine group `G`, and let `I` be a normal Hopf ideal, cutting out the normal closed subgroup `N`
with coordinate ring `H ⧸ I`. For every commutative `R`-algebra `A`, the points `g ∈ G(A)` act
on the points `N(A)` by conjugation `n ↦ g * n * g⁻¹`
(`TauCeti.HopfIdeal.IsNormal.conjPoints`). This is a group homomorphism from `G(A)` to the
automorphisms of `N(A)`, natural in `A` (`TauCeti.HopfIdeal.IsNormal.mapValue_conjPoints`), and it
is characterized by its composite with the inclusion `N(A) → G(A)`
(`TauCeti.HopfIdeal.IsNormal.mapDomain_conjPoints`).

If `N` is given by its own coordinate ring `K` and a surjective coordinate map `f : H → K` of the
inclusion `N → G`, then the conjugation by a rational point of `G` is an automorphism of the Hopf
algebra `K` (`TauCeti.HopfIdeal.IsNormal.conjugationBialgEquiv`).

When `N` is a vector group, that is when `H ⧸ I` is identified with a symmetric algebra
`SymmetricAlgebra R M` as a bialgebra, the points of `N` are the linear maps `M →ₗ[R] A`. Over a
`ℚ`-algebra, conjugation then acts on them by `A`-linear automorphisms
(`TauCeti.HopfIdeal.IsNormal.conjLinearAut`): a natural action on a vector group by group
automorphisms is linear in characteristic zero (`TauCeti.AdditiveGroup.linearAutOfNaturality`).
This is how a group acts linearly on a normal vector subgroup, for instance on the centre of its
unipotent radical.

## Main declarations

* `TauCeti.HopfIdeal.IsNormal.conjPoints`: the conjugation action of the points of the ambient
  group on the points of a normal closed subgroup.
* `TauCeti.HopfIdeal.IsNormal.mapDomain_conjPoints`: in the ambient group it is `n ↦ g * n * g⁻¹`.
* `TauCeti.HopfIdeal.IsNormal.conjPoints_mapDomain`: a point of the subgroup acts by conjugation
  in the subgroup.
* `TauCeti.HopfIdeal.IsNormal.mapValue_conjPoints`: it is natural in the value algebra.
* `TauCeti.HopfIdeal.IsNormal.isCentralPoint_conjPoints`: it preserves the central points of the
  subgroup.
* `TauCeti.HopfIdeal.IsNormal.conjugationBialgEquiv`: conjugation by a rational point of the ambient
  group, as an automorphism of the coordinate ring of the subgroup. On points it is
  `n ↦ g * n * g⁻¹` (`TauCeti.HopfIdeal.IsNormal.mapDomain_mapDomain_conjugationBialgEquiv`), and it
  is determined by this (`TauCeti.HopfIdeal.IsNormal.eq_conjugationBialgEquiv`).
* `TauCeti.HopfIdeal.IsNormal.conjLinearAut`: over a `ℚ`-algebra, conjugation on a normal vector
  subgroup, as `A`-linear automorphisms of its points.
* `TauCeti.HopfIdeal.IsNormal.conjLinearAut_apply`: these automorphisms are conjugation.
* `TauCeti.HopfIdeal.IsNormal.conjLinearAut_mapValue`: they are natural in the value algebra.

## References

* J. S. Milne, *Algebraic Groups* (2017), the proof of Theorem 16.33, where a group acts linearly
  on a normal vector subgroup by conjugation.
-/

public section

open WithConv

namespace TauCeti.HopfIdeal

universe u v w x

variable {R : Type u} [CommRing R] {H : Type v} [CommRing H] [HopfAlgebra R H]
  {I : HopfIdeal R H}

section Conjugation

/-- Restriction of points along the quotient map `H → H ⧸ I` is injective. -/
private theorem mapDomain_mkBialgHom_injective {A : Type w} [CommRing A] [Algebra R A] :
    Function.Injective
      (BialgHom.mapDomain (A := A) (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal)) :=
  BialgHom.mapDomain_injective_of_surjective _ Ideal.Quotient.mk_surjective

/-- `CommHopfAlgCat.quotientPointsSubgroup_normal`, stated for the image of restriction along
`H → H ⧸ I`, the form `MonoidHom.conjNormal` takes. -/
private theorem IsNormal.range_mapDomain_mkBialgHom_normal (hI : I.IsNormal) (A : Type w)
    [CommRing A] [Algebra R A] :
    (BialgHom.mapDomain (A := A)
      (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal)).range.Normal :=
  CommHopfAlgCat.quotientPointsSubgroup_normal (_root_.CommHopfAlgCat.of R H) I hI
    (CommAlgCat.of R A)

/-- **Conjugation on a normal closed subgroup.** For a normal Hopf ideal `I`, the points
`g ∈ G(A)` of the ambient group act on the points of the normal closed subgroup `N` cut out by
`I`, the algebra maps `H ⧸ I →ₐ[R] A`, by conjugation `n ↦ g * n * g⁻¹`
(`TauCeti.HopfIdeal.IsNormal.mapDomain_conjPoints`). It is `MonoidHom.conjNormal` for the
injective restriction map `N(A) → G(A)`, whose image is the normal subgroup
`CommHopfAlgCat.quotientPointsSubgroup`. -/
noncomputable def IsNormal.conjPoints (hI : I.IsNormal) (A : Type w) [CommRing A] [Algebra R A] :
    WithConv (H →ₐ[R] A) →* MulAut (WithConv ((H ⧸ I.toIdeal) →ₐ[R] A)) :=
  (BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom I.toIdeal)).conjNormal
    mapDomain_mkBialgHom_injective (hN := hI.range_mapDomain_mkBialgHom_normal A)

/-- The conjugation action on a normal closed subgroup is conjugation `n ↦ g * n * g⁻¹` in the
ambient group. Since restriction along `H → H ⧸ I` is injective on points, this characterizes
`TauCeti.HopfIdeal.IsNormal.conjPoints`. -/
-- Not `@[simp]`: `BialgHom.mapDomain_apply` rewrites the left-hand side first.
theorem IsNormal.mapDomain_conjPoints (hI : I.IsNormal) {A : Type w} [CommRing A]
    [Algebra R A] (g : WithConv (H →ₐ[R] A)) (n : WithConv ((H ⧸ I.toIdeal) →ₐ[R] A)) :
    BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom I.toIdeal) (hI.conjPoints A g n) =
      g * BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom I.toIdeal) n * g⁻¹ :=
  MonoidHom.apply_conjNormal (hN := hI.range_mapDomain_mkBialgHom_normal A) _ _ g n

/-- Pointwise form of `TauCeti.HopfIdeal.IsNormal.mapDomain_conjPoints`: the conjugate point
takes at the class of `x` the value of `g * n * g⁻¹` at `x`. -/
@[simp]
theorem IsNormal.conjPoints_apply_mk (hI : I.IsNormal) {A : Type w} [CommRing A]
    [Algebra R A] (g : WithConv (H →ₐ[R] A)) (n : WithConv ((H ⧸ I.toIdeal) →ₐ[R] A)) (x : H) :
    (hI.conjPoints A g n).ofConv (Ideal.Quotient.mk I.toIdeal x) =
      (g * BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom I.toIdeal) n * g⁻¹).ofConv x := by
  rw [← hI.mapDomain_conjPoints g n, BialgHom.mapDomain_apply_apply,
    Bialgebra.Quotient.mkBialgHom_apply]

/-- On the points of the normal closed subgroup itself, the conjugation action is conjugation
in the group of points of the subgroup: a point `m` of `N` acts on `N(A)` by
`n ↦ m * n * m⁻¹`. -/
theorem IsNormal.conjPoints_mapDomain (hI : I.IsNormal) {A : Type w} [CommRing A]
    [Algebra R A] (m n : WithConv ((H ⧸ I.toIdeal) →ₐ[R] A)) :
    hI.conjPoints A (BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom I.toIdeal) m) n =
      m * n * m⁻¹ := by
  apply mapDomain_mkBialgHom_injective
  rw [hI.mapDomain_conjPoints, map_mul, map_mul, map_inv]

/-- **Conjugation on a normal closed subgroup is natural in the value algebra.** -/
theorem IsNormal.mapValue_conjPoints (hI : I.IsNormal) {A : Type w} [CommRing A]
    [Algebra R A] {B : Type x} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B) (g : WithConv (H →ₐ[R] A))
    (n : WithConv ((H ⧸ I.toIdeal) →ₐ[R] A)) :
    AlgHom.mapValue φ (hI.conjPoints A g n) =
      hI.conjPoints B (AlgHom.mapValue φ g) (AlgHom.mapValue φ n) := by
  apply mapDomain_mkBialgHom_injective
  rw [BialgHom.mapDomain_mapValue_apply, hI.mapDomain_conjPoints, hI.mapDomain_conjPoints,
    BialgHom.mapDomain_mapValue_apply, map_mul, map_mul, map_inv]

/-- **Conjugation preserves the centre of a normal closed subgroup.** If a point `n` of the normal
closed subgroup `N` is central in `N`, in the sense of `TauCeti.HopfAlgebra.IsCentralPoint`, then so
is its conjugate by every point of the ambient group. -/
theorem IsNormal.isCentralPoint_conjPoints (hI : I.IsNormal) {A : Type w} [CommRing A]
    [Algebra R A] (g : WithConv (H →ₐ[R] A)) {n : WithConv ((H ⧸ I.toIdeal) →ₐ[R] A)}
    (hn : HopfAlgebra.IsCentralPoint n) : HopfAlgebra.IsCentralPoint (hI.conjPoints A g n) := by
  refine (HopfAlgebra.isCentralPoint_def _).mpr fun B _ _ φ h ↦ ?_
  -- Conjugation by the image of `g` in `G(B)` is an automorphism of `N(B)`, so it maps the
  -- commuting pair of `φ(n)` and `g⁻¹ h g` to a commuting pair.
  let c := hI.conjPoints B (AlgHom.mapValue φ g)
  have hc := (hn.commute_mapValue φ (c.symm h)).map c
  rwa [MulEquiv.apply_symm_apply, ← hI.mapValue_conjPoints] at hc

end Conjugation

section Surjective

open _root_.TauCeti.HopfAlgebra

variable {K : Type w} [CommRing K] [HopfAlgebra R K] {f : H →ₐc[R] K} {hf : Function.Surjective f}
  (hN : (kerOfSurjective f hf).IsNormal)

/-- **Conjugation by a rational point `g` of `G` on a normal closed subgroup `N`**, as an
automorphism of `N`. Here `N` is given by its coordinate ring `K` and the coordinate map `f` of the
inclusion `N → G`. -/
noncomputable def IsNormal.conjugationBialgEquiv (g : WithConv (H →ₐ[R] R)) : K ≃ₐc[R] K :=
  (kerLiftBialgEquiv f hf).symm.trans <|
    (quotientConjugationEquiv _ _ g <| le_antisymm (hN.le_conjugate g) <|
      (conjugate_le_iff_le_conjugate_inv _ _ g).mpr (hN.le_conjugate g⁻¹)).trans
        (kerLiftBialgEquiv f hf)

/-- Conjugation on `N`, applied to the restriction to `N` of a function `x` on `G`, is the
restriction of the conjugate of `x`. -/
@[simp]
theorem IsNormal.conjugationBialgEquiv_apply (g : WithConv (H →ₐ[R] R)) (x : H) :
    hN.conjugationBialgEquiv g (f x) = f (pointConjugationBialgEquiv g x) := by
  simp [conjugationBialgEquiv, ← pointConjugationBialgEquiv_toAlgHom]

/-- On coordinate rings, conjugation on `N` is the restriction to `N` of conjugation on `G`. -/
theorem IsNormal.conjugationBialgEquiv_comp (g : WithConv (H →ₐ[R] R)) :
    (hN.conjugationBialgEquiv g).toBialgHom.comp f =
      f.comp (pointConjugationBialgEquiv g).toBialgHom :=
  BialgHom.ext (hN.conjugationBialgEquiv_apply g)

/-- **The image in `G` of the conjugate of a point `n` of `N`** by a rational point `g` is
`g * n * g⁻¹`. -/
theorem IsNormal.mapDomain_mapDomain_conjugationBialgEquiv {A : Type x} [CommRing A] [Algebra R A]
    (g : WithConv (H →ₐ[R] R)) (n : WithConv (K →ₐ[R] A)) :
    BialgHom.mapDomain f (BialgHom.mapDomain (hN.conjugationBialgEquiv g).toBialgHom n) =
      AlgHom.mapValue (Algebra.ofId R A) g * BialgHom.mapDomain f n *
        (AlgHom.mapValue (Algebra.ofId R A) g)⁻¹ := by
  rw [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, hN.conjugationBialgEquiv_comp,
    BialgHom.mapDomain_comp, MonoidHom.comp_apply, mapDomain_pointConjugationBialgEquiv]

/-- Conjugation by `g` is the only homomorphism `N → N` whose composite with the inclusion in `G` is
`n ↦ g * n * g⁻¹`. -/
theorem IsNormal.eq_conjugationBialgEquiv {c : K →ₐc[R] K} {g : WithConv (H →ₐ[R] R)}
    (hc : ∀ (A : Type w) [CommRing A] [Algebra R A] (n : WithConv (K →ₐ[R] A)),
      BialgHom.mapDomain f (BialgHom.mapDomain c n) =
        AlgHom.mapValue (Algebra.ofId R A) g * BialgHom.mapDomain f n *
          (AlgHom.mapValue (Algebra.ofId R A) g)⁻¹) :
    c = (hN.conjugationBialgEquiv g).toBialgHom := by
  have h := hc K (toConv (AlgHom.id R K))
  rw [← hN.mapDomain_mapDomain_conjugationBialgEquiv] at h
  exact BialgHom.eq_of_mapDomain_id_eq (BialgHom.mapDomain_injective_of_surjective _ hf h)

/-- Conjugation by the unit is the identity. -/
@[simp]
theorem IsNormal.conjugationBialgEquiv_one :
    hN.conjugationBialgEquiv 1 = .refl R K :=
  BialgEquiv.toBialgHom_injective <| (hN.eq_conjugationBialgEquiv fun A _ _ n ↦ by
    simp [-AlgHom.mapValue_apply]).symm

/-- Conjugation by a product. The order is reversed on coordinate rings. -/
theorem IsNormal.conjugationBialgEquiv_mul (g g' : WithConv (H →ₐ[R] R)) :
    hN.conjugationBialgEquiv (g * g') =
      (hN.conjugationBialgEquiv g).trans (hN.conjugationBialgEquiv g') := by
  refine BialgEquiv.toBialgHom_injective (hN.eq_conjugationBialgEquiv fun A _ _ n ↦ ?_).symm
  rw [BialgEquiv.trans_toBialgHom, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
    hN.mapDomain_mapDomain_conjugationBialgEquiv, hN.mapDomain_mapDomain_conjugationBialgEquiv,
    map_mul, mul_inv_rev]
  simp only [mul_assoc]

/-- The inverse of conjugation by `g` is conjugation by `g⁻¹`. -/
@[simp]
theorem IsNormal.conjugationBialgEquiv_symm (g : WithConv (H →ₐ[R] R)) :
    (hN.conjugationBialgEquiv g).symm = hN.conjugationBialgEquiv g⁻¹ := by
  ext a
  have h := hN.conjugationBialgEquiv_mul g⁻¹ g
  rw [inv_mul_cancel, conjugationBialgEquiv_one] at h
  refine EquivLike.injective (hN.conjugationBialgEquiv g) ?_
  rw [BialgEquiv.apply_symm_apply, ← BialgEquiv.trans_apply, ← h, BialgEquiv.refl_apply]

end Surjective

section VectorGroup

variable {M : Type w} [AddCommMonoid M] [Module R M]

/-- Conjugation on a normal closed subgroup, transported along an identification `e` of the
subgroup with the vector group `V(M)` to the points of `V(M)`. -/
private noncomputable def vectorConjPoints (hI : I.IsNormal)
    (e : SymmetricAlgebra R M ≃ₐc[R] H ⧸ I.toIdeal) (A : Type x) [CommRing A] [Algebra R A] :
    WithConv (H →ₐ[R] A) →* MulAut (WithConv (SymmetricAlgebra R M →ₐ[R] A)) :=
  (MulAut.congr (e.mapDomainMulEquiv (A := A))).toMonoidHom.comp (hI.conjPoints A)

private theorem vectorConjPoints_apply (hI : I.IsNormal)
    (e : SymmetricAlgebra R M ≃ₐc[R] H ⧸ I.toIdeal) (A : Type x) [CommRing A] [Algebra R A]
    (g : WithConv (H →ₐ[R] A)) (P : WithConv (SymmetricAlgebra R M →ₐ[R] A)) :
    vectorConjPoints hI e A g P =
      e.mapDomainMulEquiv (hI.conjPoints A g (e.mapDomainMulEquiv.symm P)) :=
  (rfl)

private theorem vectorConjPoints_mapValue (hI : I.IsNormal)
    (e : SymmetricAlgebra R M ≃ₐc[R] H ⧸ I.toIdeal) (A B : Type x) [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] (φ : A →ₐ[R] B) (g : WithConv (H →ₐ[R] A))
    (P : WithConv (SymmetricAlgebra R M →ₐ[R] A)) :
    AlgHom.mapValue φ (vectorConjPoints hI e A g P) =
      vectorConjPoints hI e B (AlgHom.mapValue φ g) (AlgHom.mapValue φ P) := by
  simp only [vectorConjPoints_apply, BialgEquiv.mapDomainMulEquiv_apply,
    BialgEquiv.mapDomainMulEquiv_symm_apply, ← BialgHom.mapDomain_mapValue_apply,
    hI.mapValue_conjPoints]

variable [Algebra ℚ R]

/-- **Conjugation on a normal vector subgroup is linear in characteristic zero.** Let the normal
closed subgroup `N` cut out by `I` be identified by `e` with the vector group `V(M)`, whose points
over `A` are the linear maps `M →ₗ[R] A`. Over a `ℚ`-algebra `R`, each point `g ∈ G(A)` acts on
them by an `A`-linear automorphism, the conjugation `n ↦ g * n * g⁻¹`
(`TauCeti.HopfIdeal.IsNormal.conjLinearAut_apply`), naturally in `A`
(`TauCeti.HopfIdeal.IsNormal.conjLinearAut_mapValue`). -/
noncomputable def IsNormal.conjLinearAut (hI : I.IsNormal)
    (e : SymmetricAlgebra R M ≃ₐc[R] H ⧸ I.toIdeal) (A : Type x) [CommRing A] [Algebra R A] :
    WithConv (H →ₐ[R] A) →* ((M →ₗ[R] A) ≃ₗ[A] (M →ₗ[R] A)) :=
  AdditiveGroup.linearAutOfNaturality (vectorConjPoints hI e) (vectorConjPoints_mapValue hI e) A

/-- The linear automorphism through which a point `g` acts sends the linear map
`m ↦ n (e (ι m))` of a point `n` of `N`, read in `V(M)`, to the linear map of its conjugate
`g * n * g⁻¹`. -/
-- Not `@[simp]`: `BialgHom.mapDomain_apply` rewrites the left-hand side first.
theorem IsNormal.conjLinearAut_apply (hI : I.IsNormal)
    (e : SymmetricAlgebra R M ≃ₐc[R] H ⧸ I.toIdeal) (A : Type x) [CommRing A] [Algebra R A]
    (g : WithConv (H →ₐ[R] A)) (n : WithConv ((H ⧸ I.toIdeal) →ₐ[R] A)) :
    hI.conjLinearAut e A g
        ((BialgHom.mapDomain e.toBialgHom n).ofConv.toLinearMap
          ∘ₗ SymmetricAlgebra.ι R M) =
      (BialgHom.mapDomain e.toBialgHom
        (hI.conjPoints A g n)).ofConv.toLinearMap ∘ₗ SymmetricAlgebra.ι R M := by
  have h := AdditiveGroup.linearAutOfNaturality_apply (vectorConjPoints hI e)
    (vectorConjPoints_mapValue hI e) A g (e.mapDomainMulEquiv n)
  rwa [vectorConjPoints_apply, MulEquiv.symm_apply_apply, BialgEquiv.mapDomainMulEquiv_apply,
    BialgEquiv.mapDomainMulEquiv_apply] at h

/-- The linear automorphisms through which the points act by conjugation on a normal vector
subgroup are natural in the value algebra. -/
theorem IsNormal.conjLinearAut_mapValue (hI : I.IsNormal)
    (e : SymmetricAlgebra R M ≃ₐc[R] H ⧸ I.toIdeal) (A B : Type x) [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] (φ : A →ₐ[R] B) (g : WithConv (H →ₐ[R] A)) (f : M →ₗ[R] A) :
    φ.toLinearMap ∘ₗ hI.conjLinearAut e A g f =
      hI.conjLinearAut e B (AlgHom.mapValue φ g) (φ.toLinearMap ∘ₗ f) :=
  AdditiveGroup.linearAutOfNaturality_mapValue _ (vectorConjPoints_mapValue hI e) A B φ g f

end VectorGroup

end TauCeti.HopfIdeal
