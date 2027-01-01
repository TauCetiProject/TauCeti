/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Points
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.HomConjugation
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Parabolic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
public import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.Bialgebra.Hom.Convolution
import TauCeti.Algebra.Coalgebra.Comodule.PointSeparation
import TauCeti.Algebra.Polynomial.Laurent.Detection
import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# Conjugate cocharacters and the Levi subgroups of a dynamic parabolic

Let `λ : 𝔾ₘ → G` be a cocharacter of an affine group `G = Spec H`, with dynamic parabolic
`P(λ)`, dynamic unipotent subgroup `U(λ)` and dynamic Levi subgroup `Z(λ)`. A rational point
`g` of `G` conjugates `λ` to the cocharacter `gλg⁻¹ : t ↦ g λ(t) g⁻¹`
(`BialgHom.conjCocharacter`), and the dynamic subgroups of `gλg⁻¹` are the `g`-conjugates of
those of `λ`, on points over every value algebra and as closed subgroup schemes.

If `p` is a rational point of `P(λ)`, conjugation by `p` preserves `P(λ)` and `U(λ)`. Hence
`P(pλp⁻¹) = P(λ)` and `U(pλp⁻¹) = U(λ)`, and `Z(pλp⁻¹) = pZ(λ)p⁻¹` is another Levi factor of
the same parabolic, complementary to the same unipotent subgroup. The main theorem says that the
normalizer of `Z(λ)` in `P(λ)` is `Z(λ)` itself: a rational point of `P(λ)` conjugating `Z(λ)`
to itself lies in `Z(λ)`. Consequently `U(λ)` acts freely by conjugation on the Levi factors
`Z(uλu⁻¹)`: distinct rational points of `U(λ)` give distinct Levi subgroups.

The pointwise heart of the argument is the following. Write `p = uz` with `u ∈ U(λ)` and
`z ∈ Z(λ)`. If `p` conjugates the generic point `λ(T)` into `Z(λ)`, so does `u`, and then the
commutator `u λ(T) u⁻¹ λ(T)⁻¹` lies both in `Z(λ)` and, since `λ(T)` normalizes `U(λ)`, in
`U(λ)`. These meet trivially, so `u` commutes with `λ(T)`, that is `u ∈ Z(λ) ∩ U(λ) = 1`.

No field, smoothness, connectedness or reductivity hypothesis is needed. The statements about
points hold over every commutative value semiring; those about closed subgroup schemes hold
over a commutative base ring.

## Main declarations

* `BialgHom.conjCocharacter`: the conjugate of a cocharacter by a rational point. It is the
  cocharacter itself exactly for the points of `Z(λ)` (`BialgHom.conjCocharacter_eq_self_iff`).
  Conjugating a homomorphism of affine groups conjugates its composites with cocharacters
  (`BialgHom.comp_smul_hom_eq_conjCocharacter`).
* `BialgHom.genericPoint_conjCocharacter_mul_inv`: the ratio `(gλg⁻¹)(T) λ(T)⁻¹` of generic
  points. It extends over the origin for `g` in `P(λ)`
  (`BialgHom.ofPolyPoint_constPolyPoint_mul_extend_inv`).
* `BialgHom.mem_unipotent_and_conjCocharacter_eq_iff`: for cocharacters `μ` and `ν`, the rational
  points of `U(μ)` conjugating `μ` to `ν` are the values at the origin of the extensions of
  `ν(T) μ(T)⁻¹`. Such a point sends a vector of weight `i` for `μ` to its component of weight `i`
  for `ν` (`BialgHom.basePointsRepresentation_eq_cocharacterWeightProj_conjCocharacter`).
* `BialgHom.existsUnique_mem_unipotent_conjCocharacter_eq_iff`: a unique rational point of `U(μ)`
  conjugates `μ` to `ν` exactly when `ν(T) μ(T)⁻¹` has no negative coefficients.
* `BialgHom.conjCocharacter_eq_self_of_isCentralPoint` and
  `BialgHom.isCentralPoint_conjCocharacter_iff`: conjugation fixes the central cocharacters, and a
  conjugate of a cocharacter is central exactly when the cocharacter is.
* `BialgHom.isCentralPoint_iff_forall_isCentralPoint_pointsHom`: over a domain with infinitely many
  units, a cocharacter is central exactly when all its values are.
* `BialgHom.conjCocharacter_comp`: homomorphisms of groups are compatible with conjugation of
  cocharacters.
* `BialgHom.existsUnique_mem_unipotent_conjCocharacter_eq_iff_comp_of_surjective` and
  `BialgHom.exists_mem_unipotent_mapDomain_eq_of_surjective`: for cocharacters `μ` and `ν` of a
  closed subgroup `K` of `G`, with images `μ'` and `ν'` in `G`, a point of `U(μ)` conjugates `μ` to
  `ν` in `K` exactly when a point of `U(μ')` conjugates `μ'` to `ν'` in `G`, and each such point of
  `G` lies in `K`.
* `BialgHom.conj_mem_parabolic_conjCocharacter_iff`,
  `BialgHom.conj_mem_levi_conjCocharacter_iff` and
  `BialgHom.conj_mem_unipotent_conjCocharacter_iff`: the dynamic subgroups of a conjugate
  cocharacter are the conjugate subgroups, with `BialgHom.mem_parabolic_conjCocharacter_iff`,
  `BialgHom.mem_levi_conjCocharacter_iff` and `BialgHom.mem_unipotent_conjCocharacter_iff`
  testing membership by conjugating back.
* `BialgHom.limit_conjCocharacter`: the limit along a conjugate cocharacter.
* `BialgHom.parabolicDefiningHopfIdeal_conjCocharacter`,
  `BialgHom.leviDefiningHopfIdeal_conjCocharacter` and
  `BialgHom.unipotentDefiningHopfIdeal_conjCocharacter`: the same for the closed subgroup
  schemes.
* `BialgHom.parabolicDefiningHopfIdeal_conjCocharacter_of_mem_parabolic` and
  `BialgHom.unipotentDefiningHopfIdeal_conjCocharacter_of_mem_parabolic`: conjugating by a
  rational point of `P(λ)` does not change `P(λ)` or `U(λ)`.
* `BialgHom.parabolic_le_stabilizer_unipotentDefiningHopfIdeal`: the rational points of `P(λ)`
  normalize the closed subgroup `U(λ)`.
* `BialgHom.conjugate_leviDefiningHopfIdeal_eq_self_iff` and
  `BialgHom.stabilizer_leviDefiningHopfIdeal_inf_parabolic`: the normalizer of `Z(λ)` in
  `P(λ)` is `Z(λ)`, on rational points.
* `BialgHom.exists_subset_levi_conjCocharacter_iff`: a set of rational points of `P(λ)` lies in some
  `Z(pλp⁻¹)` exactly when the limit map agrees on it with conjugation by a point of `P(λ)`. By
  `BialgHom.exists_subset_levi_conjCocharacter_tfae`, a point of `U(λ)` is enough.
* `BialgHom.injOn_conjugate_leviDefiningHopfIdeal`: rational points of `U(λ)` act freely by
  conjugation on the Levi factors of `P(λ)` conjugate to `Z(λ)`.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 13.
* J. S. Milne, *Algebraic Groups*, corrected printing (2022), Theorem 25.12(c), for conjugacy of
  cocharacters by a rational point of the unipotent subgroup.
-/

public section

open WithConv TauCeti TauCeti.Cocharacter
open scoped TensorProduct

namespace BialgHom

universe u

/-! ### Conjugate cocharacters -/

section Points

variable {R H A : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]
variable [CommSemiring A] [Algebra R A]

/-- The **conjugate** `t ↦ g λ(t) g⁻¹` of a cocharacter `λ` by a rational point `g`. On
coordinate rings it is `λ` precomposed with the coordinate automorphism of `x ↦ g x g⁻¹`. -/
noncomputable def conjCocharacter (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] R)) : H →ₐc[R] LaurentPolynomial R :=
  l.comp (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom

/-- The conjugate cocharacter is `λ` precomposed with the coordinate automorphism of
`x ↦ g x g⁻¹`. -/
theorem conjCocharacter_def (l : H →ₐc[R] LaurentPolynomial R) (g : WithConv (H →ₐ[R] R)) :
    l.conjCocharacter g = l.comp (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom :=
  (rfl)

/-- On coordinates, the conjugate cocharacter precomposes with point conjugation. -/
@[simp]
theorem conjCocharacter_apply (l : H →ₐc[R] LaurentPolynomial R) (g : WithConv (H →ₐ[R] R))
    (h : H) : l.conjCocharacter g h = l (HopfAlgebra.pointConjugationAlgHom g h) := by
  rw [conjCocharacter, comp_apply]
  exact congrArg l (DFunLike.congr_fun (HopfAlgebra.pointConjugationBialgEquiv_toAlgHom g) h)

/-- Conjugating by the identity point does not change a cocharacter. -/
@[simp]
theorem conjCocharacter_one (l : H →ₐc[R] LaurentPolynomial R) : l.conjCocharacter 1 = l := by
  ext h : 1
  rw [conjCocharacter_apply, HopfAlgebra.pointConjugationAlgHom_one, AlgHom.id_apply]

/-- Conjugation fixes the trivial cocharacter. -/
@[simp]
theorem conjCocharacter_trivialCocharacter (g : WithConv (H →ₐ[R] R)) :
    (trivialCocharacter R H).conjCocharacter g = trivialCocharacter R H := by
  rw [conjCocharacter, convOne_comp]

/-- Conjugating by `g` and then by `g'` is conjugating by `g' * g`. -/
@[simp]
theorem conjCocharacter_conjCocharacter (l : H →ₐc[R] LaurentPolynomial R)
    (g g' : WithConv (H →ₐ[R] R)) :
    (l.conjCocharacter g).conjCocharacter g' = l.conjCocharacter (g' * g) := by
  ext h : 1
  rw [conjCocharacter_apply, conjCocharacter_apply, conjCocharacter_apply,
    HopfAlgebra.pointConjugationAlgHom_mul, AlgHom.comp_apply]

/-- The opposite of a conjugate cocharacter is the conjugate of the opposite cocharacter. -/
@[simp]
theorem oppositeCocharacter_conjCocharacter (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] R)) :
    (l.conjCocharacter g).oppositeCocharacter = l.oppositeCocharacter.conjCocharacter g :=
  oppositeCocharacter_comp l _

/-- Conjugating a homomorphism `s : L → H` of affine groups by a rational point conjugates the
cocharacter `s ∘ l` of `H`, for every cocharacter `l` of `L`. -/
theorem comp_smul_hom_eq_conjCocharacter {R : Type u} [CommRing R] {H L : CommHopfAlgCat.{u} R}
    (l : L →ₐc[R] LaurentPolynomial R)
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) (s : H ⟶ L) :
    l.comp (g • s).hom = (l.comp s.hom).conjCocharacter g := by
  rw [CommHopfAlgCat.smul_hom_def, CommHopfAlgCat.hom_comp,
    CommHopfAlgCat.innerConjugationIso_hom_hom, conjCocharacter, comp_assoc]

/-- For a homomorphism of groups, given by `φ` on coordinate rings, the image of the conjugate
`g λ g⁻¹` is the conjugate of the image of `λ` by the image of `g`. -/
theorem conjCocharacter_comp {K : Type*} [CommSemiring K] [HopfAlgebra R K] (φ : H →ₐc[R] K)
    (l : K →ₐc[R] LaurentPolynomial R) (g : WithConv (K →ₐ[R] R)) :
    (l.conjCocharacter g).comp φ = (l.comp φ).conjCocharacter (mapDomain φ g) := by
  ext h : 1
  rw [comp_apply, conjCocharacter_apply, conjCocharacter_apply, comp_apply]
  exact congrArg l (DFunLike.congr_fun (φ.comp_pointConjugationAlgHom_mapDomain g) h).symm

/-- The conjugate cocharacter sends a unit `t` to `g λ(t) g⁻¹`. -/
theorem pointsHom_conjCocharacter (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] R)) (t : Aˣ) :
    pointsHom A (l.conjCocharacter g) t =
      AlgHom.mapValue (H := H) (Algebra.ofId R A) g * pointsHom A l t *
        (AlgHom.mapValue (H := H) (Algebra.ofId R A) g)⁻¹ := by
  rw [pointsHom_apply, pointsHom_apply, conjCocharacter, mapDomain_comp, MonoidHom.comp_apply,
    HopfAlgebra.mapDomain_pointConjugationBialgEquiv]

/-- The generic point of the conjugate cocharacter is `g λ(T) g⁻¹`. -/
theorem genericPoint_conjCocharacter (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] R)) :
    genericPoint A (l.conjCocharacter g) =
      AlgHom.mapValue (H := H) (Algebra.ofId R (LaurentPolynomial A)) g * genericPoint A l *
        (AlgHom.mapValue (H := H) (Algebra.ofId R (LaurentPolynomial A)) g)⁻¹ := by
  rw [genericPoint_eq_pointsHom, genericPoint_eq_pointsHom, pointsHom_conjCocharacter]

/-- Over the base ring, the generic point of the conjugate cocharacter is the conjugate of `λ(T)` by
the constant point `g`. -/
theorem genericPoint_self_conjCocharacter (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] R)) :
    genericPoint R (l.conjCocharacter g) =
      constPoint R g * genericPoint R l * (constPoint R g)⁻¹ := by
  rw [genericPoint_conjCocharacter, ← constPoint_mapValue_ofId, Algebra.ofId_self,
    AlgHom.mapValue_id, MonoidHom.id_apply]

/-- A rational point conjugates `λ` to itself exactly when it lies in the Levi subgroup `Z(λ)`. -/
theorem conjCocharacter_eq_self_iff (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] R)) : l.conjCocharacter g = l ↔ g ∈ levi R l := by
  rw [← genericPoint_injective.eq_iff, genericPoint_self_conjCocharacter, mem_levi_iff,
    conjugate_apply, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, eq_comm]

/-- The ratio of the generic points of `gλg⁻¹` and `λ` is a constant times a conjugate:
`g λ(T) g⁻¹ λ(T)⁻¹ = g (λ(T) g⁻¹ λ(T)⁻¹)`. -/
theorem genericPoint_conjCocharacter_mul_inv (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] R)) :
    genericPoint A (l.conjCocharacter g) * (genericPoint A l)⁻¹ =
      constPoint A (AlgHom.mapValue (H := H) (Algebra.ofId R A) g) *
        conjugate A l (AlgHom.mapValue (H := H) (Algebra.ofId R A) g)⁻¹ := by
  rw [genericPoint_conjCocharacter, conjugate_apply, map_inv, constPoint_mapValue_ofId]
  simp only [mul_assoc]

/-- **The dynamic parabolic of a conjugate cocharacter** is the conjugate parabolic:
`P(gλg⁻¹) = gP(λ)g⁻¹`. -/
theorem conj_mem_parabolic_conjCocharacter_iff (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] R)) (x : WithConv (H →ₐ[R] A)) :
    AlgHom.mapValue (H := H) (Algebra.ofId R A) g * x *
          (AlgHom.mapValue (H := H) (Algebra.ofId R A) g)⁻¹ ∈
        parabolic A (l.conjCocharacter g) ↔ x ∈ parabolic A l := by
  rw [← HopfAlgebra.mapDomain_pointConjugationBialgEquiv, conjCocharacter]
  exact (mem_parabolic_iff_of_surjective _
    (HopfAlgebra.pointConjugationBialgEquiv_surjective g) l x).symm

/-- **The dynamic Levi of a conjugate cocharacter** is the conjugate Levi:
`Z(gλg⁻¹) = gZ(λ)g⁻¹`. -/
theorem conj_mem_levi_conjCocharacter_iff (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] R)) (x : WithConv (H →ₐ[R] A)) :
    AlgHom.mapValue (H := H) (Algebra.ofId R A) g * x *
          (AlgHom.mapValue (H := H) (Algebra.ofId R A) g)⁻¹ ∈
        levi A (l.conjCocharacter g) ↔ x ∈ levi A l := by
  rw [← HopfAlgebra.mapDomain_pointConjugationBialgEquiv, conjCocharacter]
  exact (mem_levi_iff_of_surjective _
    (HopfAlgebra.pointConjugationBialgEquiv_surjective g) l x).symm

/-- **The dynamic unipotent subgroup of a conjugate cocharacter** is the conjugate subgroup:
`U(gλg⁻¹) = gU(λ)g⁻¹`. -/
theorem conj_mem_unipotent_conjCocharacter_iff (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] R)) (x : WithConv (H →ₐ[R] A)) :
    AlgHom.mapValue (H := H) (Algebra.ofId R A) g * x *
          (AlgHom.mapValue (H := H) (Algebra.ofId R A) g)⁻¹ ∈
        unipotent A (l.conjCocharacter g) ↔ x ∈ unipotent A l := by
  rw [← HopfAlgebra.mapDomain_pointConjugationBialgEquiv, conjCocharacter]
  exact (mem_unipotent_iff_of_surjective _
    (HopfAlgebra.pointConjugationBialgEquiv_surjective g) l x).symm

/-- A point lies in `P(gλg⁻¹)` exactly when its conjugate by `g⁻¹` lies in `P(λ)`. -/
theorem mem_parabolic_conjCocharacter_iff (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] R)) (x : WithConv (H →ₐ[R] A)) :
    x ∈ parabolic A (l.conjCocharacter g) ↔
      (AlgHom.mapValue (H := H) (Algebra.ofId R A) g)⁻¹ * x *
        AlgHom.mapValue (H := H) (Algebra.ofId R A) g ∈ parabolic A l := by
  rw [← conj_mem_parabolic_conjCocharacter_iff l g, mul_assoc, mul_inv_cancel_right,
    mul_inv_cancel_left]

/-- **The limit along a conjugate cocharacter** is the conjugate of the limit along the cocharacter
at the point conjugated back: `lim_{gλg⁻¹}(x) = g * lim_λ(g⁻¹ * x * g) * g⁻¹`. -/
theorem limit_conjCocharacter (l : H →ₐc[R] LaurentPolynomial R) (g : WithConv (H →ₐ[R] R))
    {x : WithConv (H →ₐ[R] A)} (hx : x ∈ parabolic A (l.conjCocharacter g)) :
    limit A (l.conjCocharacter g) ⟨x, hx⟩ =
      AlgHom.mapValue (H := H) (Algebra.ofId R A) g *
        limit A l ⟨(AlgHom.mapValue (H := H) (Algebra.ofId R A) g)⁻¹ * x *
          AlgHom.mapValue (H := H) (Algebra.ofId R A) g,
          (mem_parabolic_conjCocharacter_iff l g x).mp hx⟩ *
        (AlgHom.mapValue (H := H) (Algebra.ofId R A) g)⁻¹ := by
  rw [← HopfAlgebra.mapDomain_pointConjugationBialgEquiv, mapDomain_limit]
  -- `conjCocharacter` is this composite by definition.
  refine congrArg (limit A (l.comp _)) (Subtype.ext ?_)
  simp only [HopfAlgebra.mapDomain_pointConjugationBialgEquiv]
  group

/-- A point lies in `Z(gλg⁻¹)` exactly when its conjugate by `g⁻¹` lies in `Z(λ)`. -/
theorem mem_levi_conjCocharacter_iff (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] R)) (x : WithConv (H →ₐ[R] A)) :
    x ∈ levi A (l.conjCocharacter g) ↔
      (AlgHom.mapValue (H := H) (Algebra.ofId R A) g)⁻¹ * x *
        AlgHom.mapValue (H := H) (Algebra.ofId R A) g ∈ levi A l := by
  rw [← conj_mem_levi_conjCocharacter_iff l g, mul_assoc, mul_inv_cancel_right,
    mul_inv_cancel_left]

/-- A point lies in `U(gλg⁻¹)` exactly when its conjugate by `g⁻¹` lies in `U(λ)`. -/
theorem mem_unipotent_conjCocharacter_iff (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] R)) (x : WithConv (H →ₐ[R] A)) :
    x ∈ unipotent A (l.conjCocharacter g) ↔
      (AlgHom.mapValue (H := H) (Algebra.ofId R A) g)⁻¹ * x *
        AlgHom.mapValue (H := H) (Algebra.ofId R A) g ∈ unipotent A l := by
  rw [← conj_mem_unipotent_conjCocharacter_iff l g, mul_assoc, mul_inv_cancel_right,
    mul_inv_cancel_left]

/-- Conjugating by a point of the dynamic parabolic does not change it: `P(pλp⁻¹) = P(λ)` for a
rational point `p` of `P(λ)`. -/
@[simp]
theorem parabolic_conjCocharacter_of_mem_parabolic (l : H →ₐc[R] LaurentPolynomial R)
    {p : WithConv (H →ₐ[R] R)} (hp : p ∈ parabolic R l) :
    parabolic A (l.conjCocharacter p) = parabolic A l := by
  set q := AlgHom.mapValue (H := H) (Algebra.ofId R A) p
  have hq : q ∈ parabolic A l := parabolic_le_comap (Algebra.ofId R A) hp
  ext x
  rw [mem_parabolic_conjCocharacter_iff, Subgroup.mul_mem_cancel_right _ hq,
    Subgroup.mul_mem_cancel_left _ (inv_mem hq)]

/-- Conjugating by a point of the dynamic parabolic does not change the dynamic unipotent
subgroup: `U(pλp⁻¹) = U(λ)` for a rational point `p` of `P(λ)`. -/
@[simp]
theorem unipotent_conjCocharacter_of_mem_parabolic (l : H →ₐc[R] LaurentPolynomial R)
    {p : WithConv (H →ₐ[R] R)} (hp : p ∈ parabolic R l) :
    unipotent A (l.conjCocharacter p) = unipotent A l := by
  set q := AlgHom.mapValue (H := H) (Algebra.ofId R A) p
  have hq : q ∈ parabolic A l := parabolic_le_comap (Algebra.ofId R A) hp
  ext x
  -- `q` also lies in `P(pλp⁻¹) = P(λ)`, so it normalizes `U(pλp⁻¹)` as well.
  have hq' : q ∈ parabolic A (l.conjCocharacter p) := by
    rwa [parabolic_conjCocharacter_of_mem_parabolic l hp]
  refine ⟨fun h => (conj_mem_unipotent_conjCocharacter_iff l p x).mp (conj_mem_unipotent hq' h),
    fun h => (mem_unipotent_conjCocharacter_iff l p x).mpr ?_⟩
  simpa only [inv_inv] using conj_mem_unipotent (inv_mem hq) h

/-- For a rational point `p` of `P(λ)`, the ratio `(pλp⁻¹)(T) λ(T)⁻¹` of generic points extends over
the origin: it comes from `p` times the extension of `λ(T) p⁻¹ λ(T)⁻¹`. -/
theorem ofPolyPoint_constPolyPoint_mul_extend_inv (l : H →ₐc[R] LaurentPolynomial R)
    (p : parabolic R l) :
    ofPolyPoint R (constPolyPoint R p.val * extend R l p⁻¹) =
      genericPoint R (l.conjCocharacter p) * (genericPoint R l)⁻¹ := by
  rw [genericPoint_conjCocharacter_mul_inv]
  simp only [Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply, map_mul,
    ofPolyPoint_constPolyPoint, ofPolyPoint_extend, InvMemClass.coe_inv]

/-- If the ratio `ν(T) μ(T)⁻¹` extends over the origin, its value there conjugates `μ` to `ν`. -/
private theorem conjCocharacter_evalZeroPoint_of_ofPolyPoint_eq
    (μ : H →ₐc[R] LaurentPolynomial R) {ν : H →ₐc[R] LaurentPolynomial R}
    {F : WithConv (H →ₐ[R] Polynomial R)}
    (hF : ofPolyPoint R F = genericPoint R ν * (genericPoint R μ)⁻¹) :
    μ.conjCocharacter (evalZeroPoint R F) = ν := by
  apply genericPoint_injective
  rw [genericPoint_conjCocharacter, mul_inv_eq_iff_eq_mul]
  set u := AlgHom.mapValue (H := H) (Algebra.ofId R (LaurentPolynomial R)) (evalZeroPoint R F)
  -- Both `u μ(T)` and `ν(T) u` send a vector `w` of weight `i` for `μ` to `Tⁱ ⊗ p(w)`, with `p` the
  -- projection to weight `i` for `ν`.
  have hl {i : ℤ} {w : H} (hw : w ∈ μ.cocharacterWeightSpace H i) :
      Comodule.endOfPoint H (u * genericPoint R μ).ofConv (1 ⊗ₜ[R] w) =
        LaurentPolynomial.T i ⊗ₜ[R] ν.cocharacterWeightProj H i w := by
    simp only [u, Comodule.endOfPoint_convMul, LinearMap.comp_apply, one_mul,
      μ.endOfPoint_genericPoint_tmul_of_mem_cocharacterWeightSpace _ hw,
      Comodule.endOfPoint_mapValue_algebraOfId_tmul,
      μ.basePointsRepresentation_evalZeroPoint_of_mem_cocharacterWeightSpace hF hw]
  have hr {i : ℤ} {w : H} (hw : w ∈ μ.cocharacterWeightSpace H i) :
      Comodule.endOfPoint H (genericPoint R ν * u).ofConv (1 ⊗ₜ[R] w) =
        LaurentPolynomial.T i ⊗ₜ[R] ν.cocharacterWeightProj H i w := by
    simp only [u, Comodule.endOfPoint_convMul, LinearMap.comp_apply, one_mul,
      Comodule.endOfPoint_mapValue_algebraOfId_tmul,
      μ.basePointsRepresentation_evalZeroPoint_of_mem_cocharacterWeightSpace hF hw,
      ν.endOfPoint_genericPoint_tmul_of_mem_cocharacterWeightSpace _
        (ν.cocharacterWeightProj_mem i w)]
  -- The regular representation separates points, and the weight vectors span it.
  refine WithConv.ofConv_injective
    (Comodule.eq_of_endOfPoint_eq_of_matrixCoefficientSubalgebra_eq_top _ _
      (LinearMap.ext_one_tmul fun x ↦ ?_) Comodule.regular_matrixCoefficientSubalgebra_eq_top)
  let ι : H →ₗ[R] LaurentPolynomial R ⊗[R] H := TensorProduct.mk R _ H 1
  exact DFunLike.congr_fun (Submodule.hom_ext_of_iSup_eq_top
    (μ.iSup_cocharacterWeightSpace_eq_top H)
    (f := (Comodule.endOfPoint H (u * genericPoint R μ).ofConv).restrictScalars R ∘ₗ ι)
    (g := (Comodule.endOfPoint H (genericPoint R ν * u).ofConv).restrictScalars R ∘ₗ ι)
    fun i w hw ↦ (hl hw).trans (hr hw).symm) x

/-- **The unipotent points conjugating `μ` to `ν`.** They are the values at the origin of the
extensions of `ν(T) μ(T)⁻¹` to a point over `R[X]`. -/
theorem mem_unipotent_and_conjCocharacter_eq_iff (μ ν : H →ₐc[R] LaurentPolynomial R)
    {u : WithConv (H →ₐ[R] R)} :
    u ∈ unipotent R μ ∧ μ.conjCocharacter u = ν ↔
      ∃ F : WithConv (H →ₐ[R] Polynomial R),
        ofPolyPoint R F = genericPoint R ν * (genericPoint R μ)⁻¹ ∧ evalZeroPoint R F = u := by
  constructor
  · rintro ⟨hu, rfl⟩
    obtain ⟨hp, hl⟩ := mem_unipotent_iff.mp hu
    refine ⟨_, μ.ofPolyPoint_constPolyPoint_mul_extend_inv ⟨u, hp⟩, ?_⟩
    rw [map_mul, ← limit_apply]
    simp [hl]
  · rintro ⟨F, hF, rfl⟩
    have hconj := μ.conjCocharacter_evalZeroPoint_of_ofPolyPoint_eq hF
    set u := evalZeroPoint R F
    have hratio : ofPolyPoint R F = constPoint R u * conjugate R μ u⁻¹ := by
      rw [hF, ← hconj, genericPoint_conjCocharacter_mul_inv]
      simp only [Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply]
    -- The conjugate of `u⁻¹` along `μ` is `u⁻¹ F`, whose own value at the origin is `1`.
    have hext : ofPolyPoint R (constPolyPoint R u⁻¹ * F) = conjugate R μ u⁻¹ := by
      simp only [map_mul, map_inv, ofPolyPoint_constPolyPoint, hratio, inv_mul_cancel_left]
    refine ⟨inv_mem_iff.mp (mem_unipotent_iff.mpr ⟨mem_parabolic_of_eq hext, ?_⟩), hconj⟩
    rw [limit_apply, extend_unique hext, map_mul, evalZeroPoint_constPolyPoint, inv_mul_cancel]

/-- A rational point `u` of `U(μ)` sends a vector of weight `i` for `μ` to its component of
weight `i` for the conjugate `uμu⁻¹`. -/
theorem basePointsRepresentation_eq_cocharacterWeightProj_conjCocharacter
    (μ : H →ₐc[R] LaurentPolynomial R) {u : WithConv (H →ₐ[R] R)} (hu : u ∈ unipotent R μ)
    {V : Type*} [AddCommMonoid V] [Module R V] [Comodule R H V]
    {i : ℤ} {v : V} (hv : v ∈ μ.cocharacterWeightSpace V i) :
    Comodule.basePointsRepresentation V u v =
      (μ.conjCocharacter u).cocharacterWeightProj V i v := by
  obtain ⟨F, hF, rfl⟩ := (μ.mem_unipotent_and_conjCocharacter_eq_iff _).mp ⟨hu, rfl⟩
  exact μ.basePointsRepresentation_evalZeroPoint_of_mem_cocharacterWeightSpace hF hv

/-- **Existence and uniqueness of the unipotent conjugator.** A unique point of `U(μ)` conjugates
`μ` to `ν` exactly when `ν(T) μ(T)⁻¹` has no negative coefficients. -/
theorem existsUnique_mem_unipotent_conjCocharacter_eq_iff (μ ν : H →ₐc[R] LaurentPolynomial R) :
    (∃! u, u ∈ unipotent R μ ∧ μ.conjCocharacter u = ν) ↔
      ∀ x : H, ∀ n : ℤ, n < 0 →
        ((genericPoint R ν * (genericPoint R μ)⁻¹).ofConv x).coeff n = 0 := by
  simp only [mem_unipotent_and_conjCocharacter_eq_iff, ← exists_ofPolyPoint_eq_iff]
  constructor
  · rintro ⟨_, ⟨F, hF, _⟩, _⟩
    exact ⟨F, hF⟩
  · rintro ⟨F, hF⟩
    refine ⟨_, ⟨F, hF, rfl⟩, ?_⟩
    rintro _ ⟨G, hG, rfl⟩
    rw [ofPolyPoint_injective R (hG.trans hF.symm)]

/-- **Unipotent conjugacy in a closed subgroup.** Let `K` be a closed subgroup of `G`, given by a
surjection `φ` of coordinate rings, and let `μ` and `ν` be cocharacters of `K`. A unique point of
the subgroup `U(μ)` of `K` conjugates `μ` to `ν` exactly when a unique point of the subgroup
`U(μ ∘ φ)` of `G` conjugates `μ ∘ φ` to `ν ∘ φ`. By
`BialgHom.exists_mem_unipotent_mapDomain_eq_of_surjective` it is the same point. -/
theorem existsUnique_mem_unipotent_conjCocharacter_eq_iff_comp_of_surjective {K : Type*}
    [CommSemiring K] [HopfAlgebra R K] {φ : H →ₐc[R] K} (hφ : Function.Surjective φ)
    (μ ν : K →ₐc[R] LaurentPolynomial R) :
    (∃! u, u ∈ unipotent R μ ∧ μ.conjCocharacter u = ν) ↔
      ∃! w, w ∈ unipotent R (μ.comp φ) ∧ (μ.comp φ).conjCocharacter w = ν.comp φ := by
  -- The ratio of the composite cocharacters at `x` is the ratio of `μ` and `ν` at `φ x`.
  rw [existsUnique_mem_unipotent_conjCocharacter_eq_iff,
    existsUnique_mem_unipotent_conjCocharacter_eq_iff, hφ.forall]
  simp only [← mapDomain_genericPoint, ← map_inv, ← map_mul, mapDomain_apply_apply]

/-- Let `K` be a closed subgroup of `G`, given by a surjection `φ` of coordinate rings, and let `μ`
and `ν` be cocharacters of `K`. Every point of the subgroup `U(μ ∘ φ)` of `G` that
conjugates `μ ∘ φ` to `ν ∘ φ` is the image of a point of the subgroup `U(μ)` of `K` that conjugates
`μ` to `ν`. -/
theorem exists_mem_unipotent_mapDomain_eq_of_surjective {K : Type*} [CommSemiring K]
    [HopfAlgebra R K] {φ : H →ₐc[R] K} (hφ : Function.Surjective φ)
    {μ ν : K →ₐc[R] LaurentPolynomial R} {w : WithConv (H →ₐ[R] R)}
    (hw : w ∈ unipotent R (μ.comp φ)) (h : (μ.comp φ).conjCocharacter w = ν.comp φ) :
    ∃ u ∈ unipotent R μ, μ.conjCocharacter u = ν ∧ mapDomain φ u = w := by
  have hG : ∃! w, w ∈ unipotent R (μ.comp φ) ∧ (μ.comp φ).conjCocharacter w = ν.comp φ := by
    obtain ⟨F, hF, -⟩ := (mem_unipotent_and_conjCocharacter_eq_iff _ _).mp ⟨hw, h⟩
    exact (existsUnique_mem_unipotent_conjCocharacter_eq_iff _ _).mpr
      (exists_ofPolyPoint_eq_iff.mp ⟨F, hF⟩)
  obtain ⟨u, ⟨hu, rfl⟩, -⟩ :=
    (existsUnique_mem_unipotent_conjCocharacter_eq_iff_comp_of_surjective hφ μ ν).mpr hG
  exact ⟨u, hu, rfl, hG.unique ⟨mapDomain_mem_unipotent φ μ hu, (conjCocharacter_comp φ μ u).symm⟩
    ⟨hw, h⟩⟩

/-- The rational points of `P(gλg⁻¹)`, for a rational point `g`, are the `x` with `g⁻¹ x g` in
`P(λ)`. -/
theorem mem_parabolic_conjCocharacter_iff_inv_mul_mul_mem {l : H →ₐc[R] LaurentPolynomial R}
    {g x : WithConv (H →ₐ[R] R)} :
    x ∈ parabolic R (l.conjCocharacter g) ↔ g⁻¹ * x * g ∈ parabolic R l := by
  rw [mem_parabolic_conjCocharacter_iff, Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply]

/-- The rational points of `Z(gλg⁻¹)`, for a rational point `g`, are the `x` with `g⁻¹ x g` in
`Z(λ)`. -/
theorem mem_levi_conjCocharacter_iff_inv_mul_mul_mem {l : H →ₐc[R] LaurentPolynomial R}
    {g x : WithConv (H →ₐ[R] R)} :
    x ∈ levi R (l.conjCocharacter g) ↔ g⁻¹ * x * g ∈ levi R l := by
  rw [mem_levi_conjCocharacter_iff, Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply]

/-- For a set `S` of rational points of `P(λ)`, the following are equivalent: `S` lies in a Levi
subgroup `Z(pλp⁻¹)`, for a rational point `p` of `P(λ)`; the limit map of `P(λ)` agrees on `S` with
conjugation by a rational point of `U(λ)`; it agrees on `S` with conjugation by a rational point of
`P(λ)`. -/
theorem exists_subset_levi_conjCocharacter_tfae {l : H →ₐc[R] LaurentPolynomial R}
    {S : Set (WithConv (H →ₐ[R] R))} (hS : S ⊆ parabolic R l) :
    [∃ p ∈ parabolic R l, S ⊆ levi R (l.conjCocharacter p),
      ∃ u ∈ unipotent R l, ∀ x (hx : x ∈ S), limit R l ⟨x, hS hx⟩ = u * x * u⁻¹,
      ∃ q ∈ parabolic R l, ∀ x (hx : x ∈ S), limit R l ⟨x, hS hx⟩ = q * x * q⁻¹].TFAE := by
  tfae_have 1 → 2 := by
    rintro ⟨p, hp, hle⟩
    refine ⟨limit R l ⟨p, hp⟩ * p⁻¹, by simpa using inv_mem (mul_limit_inv_mem_unipotent hp),
      fun x hx ↦ ?_⟩
    have hy := mem_levi_conjCocharacter_iff_inv_mul_mul_mem.mp (hle hx)
    have hxy : (⟨x, hS hx⟩ : parabolic R l) =
        ⟨p, hp⟩ * ⟨p⁻¹ * x * p, levi_le_parabolic hy⟩ * ⟨p, hp⟩⁻¹ :=
      Subtype.ext (by simp [mul_assoc])
    rw [hxy, map_mul, map_mul, map_inv, limit_of_mem_levi hy]
    group
  tfae_have 2 → 3 := fun ⟨u, hu, h⟩ ↦ ⟨u, unipotent_le_parabolic hu, h⟩
  tfae_have 3 → 1 := by
    rintro ⟨q, hq, h⟩
    refine ⟨q⁻¹, inv_mem hq, fun x hx ↦ ?_⟩
    rw [SetLike.mem_coe, mem_levi_conjCocharacter_iff_inv_mul_mul_mem, inv_inv, ← h x hx]
    exact limit_mem_levi _
  tfae_finish

/-- A set of rational points of `P(λ)` lies in a Levi subgroup `Z(pλp⁻¹)`, for a rational point `p`
of `P(λ)`, exactly when the limit map of `P(λ)` agrees on it with conjugation by a rational point of
`P(λ)`. -/
theorem exists_subset_levi_conjCocharacter_iff {l : H →ₐc[R] LaurentPolynomial R}
    {S : Set (WithConv (H →ₐ[R] R))} (hS : S ⊆ parabolic R l) :
    (∃ p ∈ parabolic R l, S ⊆ levi R (l.conjCocharacter p)) ↔
      ∃ q ∈ parabolic R l, ∀ x (hx : x ∈ S), limit R l ⟨x, hS hx⟩ = q * x * q⁻¹ :=
  (exists_subset_levi_conjCocharacter_tfae hS).out 1 3

end Points

section Central

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]

/-- Conjugation fixes the central cocharacters. -/
theorem conjCocharacter_eq_self_of_isCentralPoint {l : H →ₐc[R] LaurentPolynomial R}
    (hl : HopfAlgebra.IsCentralPoint (toConv l.toAlgHom)) (g : WithConv (H →ₐ[R] R)) :
    l.conjCocharacter g = l := by
  ext h : 1
  rw [conjCocharacter_apply]
  exact DFunLike.congr_fun (hl.comp_pointConjugationAlgHom_eq_self g) h

/-- A conjugate of a cocharacter is central exactly when the cocharacter is. -/
@[simp]
theorem isCentralPoint_conjCocharacter_iff (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] R)) :
    HopfAlgebra.IsCentralPoint (toConv (l.conjCocharacter g).toAlgHom) ↔
      HopfAlgebra.IsCentralPoint (toConv l.toAlgHom) := by
  rw [← HopfAlgebra.isCentralPoint_mapDomain_bialgEquiv_iff
    (HopfAlgebra.pointConjugationBialgEquiv g) (toConv l.toAlgHom), mapDomain_apply,
    conjCocharacter, comp_toAlgHom, ofConv_toConv]

/-- **A cocharacter is central exactly when its values are central**, over a domain with infinitely
many units. Here a central point commutes with the points over every algebra. -/
theorem isCentralPoint_iff_forall_isCentralPoint_pointsHom [IsDomain R] [Infinite Rˣ]
    [Module.Free R H] {l : H →ₐc[R] LaurentPolynomial R} :
    HopfAlgebra.IsCentralPoint (toConv l.toAlgHom) ↔
      ∀ z : Rˣ, HopfAlgebra.IsCentralPoint (pointsHom R l z) := by
  have hl (z : Rˣ) :
      pointsHom R l z = AlgHom.mapValue (laurentEval (R := R) z) (toConv l.toAlgHom) := by
    rw [pointsHom_apply, mapDomain_apply, AlgHom.mapValue_apply, ofConv_toConv, ofConv_toConv]
  refine ⟨fun h z ↦ hl z ▸ h.mapValue _, fun h ↦ ?_⟩
  rw [HopfAlgebra.isCentralPoint_iff_forall_map_comul_eq]
  refine fun x ↦ eq_of_forall_rTensor_laurentEval_eq fun z ↦ ?_
  have key (t : H ⊗[R] H) : (laurentEval (R := R) z).toLinearMap.rTensor H
      (Algebra.TensorProduct.map l.toAlgHom (AlgHom.id R H) t) =
        Algebra.TensorProduct.map (pointsHom R l z).ofConv (AlgHom.id R H) t := by
    induction t using TensorProduct.inductionOn with
    | tmul a b => simp [hl]
    | add a b ha hb => simp only [map_add, ha, hb]
  exact (key _).trans <|
    ((HopfAlgebra.isCentralPoint_iff_forall_map_comul_eq _).mp (h z) x).trans (key _).symm

end Central

/-! ### The closed subgroup schemes -/

section HopfIdeal

universe v

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [HopfAlgebra R H]

/-- The defining Hopf ideal of `P(gλg⁻¹)` is the `g`-conjugate of that of `P(λ)`. -/
theorem parabolicDefiningHopfIdeal_conjCocharacter (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] R)) :
    parabolicDefiningHopfIdeal (l.conjCocharacter g) = (parabolicDefiningHopfIdeal l).conjugate g :=
  HopfIdeal.eq_conjugate_of_forall_mem_iff g <| by
    rintro ⟨A⟩ x
    rw [quotientPointsSubgroup_parabolicDefiningHopfIdeal,
      quotientPointsSubgroup_parabolicDefiningHopfIdeal]
    exact conj_mem_parabolic_conjCocharacter_iff l g x

/-- The defining Hopf ideal of `Z(gλg⁻¹)` is the `g`-conjugate of that of `Z(λ)`. -/
theorem leviDefiningHopfIdeal_conjCocharacter (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] R)) :
    leviDefiningHopfIdeal (l.conjCocharacter g) = (leviDefiningHopfIdeal l).conjugate g :=
  HopfIdeal.eq_conjugate_of_forall_mem_iff g fun A x => by
    rw [quotientPointsSubgroup_leviDefiningHopfIdeal, quotientPointsSubgroup_leviDefiningHopfIdeal]
    exact conj_mem_levi_conjCocharacter_iff l g x

/-- The defining Hopf ideal of `U(gλg⁻¹)` is the `g`-conjugate of that of `U(λ)`. -/
theorem unipotentDefiningHopfIdeal_conjCocharacter (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] R)) :
    (l.conjCocharacter g).unipotentDefiningHopfIdeal = l.unipotentDefiningHopfIdeal.conjugate g :=
  HopfIdeal.eq_conjugate_of_forall_mem_iff g <| by
    rintro ⟨A⟩ x
    rw [quotientPointsSubgroup_unipotentDefiningHopfIdeal,
      quotientPointsSubgroup_unipotentDefiningHopfIdeal]
    exact conj_mem_unipotent_conjCocharacter_iff l g x

/-- For a rational point `p` of `P(λ)`, the closed subgroup schemes `P(pλp⁻¹)` and `P(λ)`
coincide. -/
@[simp]
theorem parabolicDefiningHopfIdeal_conjCocharacter_of_mem_parabolic
    (l : H →ₐc[R] LaurentPolynomial R) {p : WithConv (H →ₐ[R] R)} (hp : p ∈ parabolic R l) :
    parabolicDefiningHopfIdeal (l.conjCocharacter p) = parabolicDefiningHopfIdeal l := by
  apply HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq (H := _root_.CommHopfAlgCat.of R H)
  rintro ⟨A⟩
  rw [quotientPointsSubgroup_parabolicDefiningHopfIdeal,
    quotientPointsSubgroup_parabolicDefiningHopfIdeal,
    parabolic_conjCocharacter_of_mem_parabolic l hp]

/-- For a rational point `p` of `P(λ)`, the closed subgroup schemes `U(pλp⁻¹)` and `U(λ)`
coincide. -/
@[simp]
theorem unipotentDefiningHopfIdeal_conjCocharacter_of_mem_parabolic
    (l : H →ₐc[R] LaurentPolynomial R) {p : WithConv (H →ₐ[R] R)} (hp : p ∈ parabolic R l) :
    (l.conjCocharacter p).unipotentDefiningHopfIdeal = l.unipotentDefiningHopfIdeal := by
  apply HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq (H := _root_.CommHopfAlgCat.of R H)
  rintro ⟨A⟩
  rw [quotientPointsSubgroup_unipotentDefiningHopfIdeal,
    quotientPointsSubgroup_unipotentDefiningHopfIdeal,
    unipotent_conjCocharacter_of_mem_parabolic l hp]

/-- A rational point of `P(λ)` normalizes `P(λ)`. -/
theorem conjugate_parabolicDefiningHopfIdeal_eq_self_of_mem_parabolic
    (l : H →ₐc[R] LaurentPolynomial R) {p : WithConv (H →ₐ[R] R)} (hp : p ∈ parabolic R l) :
    (parabolicDefiningHopfIdeal l).conjugate p = parabolicDefiningHopfIdeal l := by
  rw [← parabolicDefiningHopfIdeal_conjCocharacter,
    parabolicDefiningHopfIdeal_conjCocharacter_of_mem_parabolic l hp]

/-- A rational point of `P(λ)` normalizes `U(λ)`. -/
theorem conjugate_unipotentDefiningHopfIdeal_eq_self_of_mem_parabolic
    (l : H →ₐc[R] LaurentPolynomial R) {p : WithConv (H →ₐ[R] R)} (hp : p ∈ parabolic R l) :
    l.unipotentDefiningHopfIdeal.conjugate p = l.unipotentDefiningHopfIdeal := by
  rw [← unipotentDefiningHopfIdeal_conjCocharacter,
    unipotentDefiningHopfIdeal_conjCocharacter_of_mem_parabolic l hp]

/-- The rational points of `P(λ)` lie in the stabilizer of the closed subgroup `U(λ)` under
conjugation. -/
theorem parabolic_le_stabilizer_unipotentDefiningHopfIdeal (l : H →ₐc[R] LaurentPolynomial R) :
    parabolic R l ≤ MulAction.stabilizer (WithConv (H →ₐ[R] R)) l.unipotentDefiningHopfIdeal :=
  fun _ hp ↦ HopfIdeal.mem_stabilizer_iff_conjugate_eq_self.mpr <|
    l.conjugate_unipotentDefiningHopfIdeal_eq_self_of_mem_parabolic hp

/-- **The normalizer of the dynamic Levi in the dynamic parabolic is the Levi.** A rational
point `p` of `P(λ)` conjugates the closed subgroup `Z(λ)` to itself exactly when `p` lies in
`Z(λ)`. -/
theorem conjugate_leviDefiningHopfIdeal_eq_self_iff (l : H →ₐc[R] LaurentPolynomial R)
    {p : WithConv (H →ₐ[R] R)} (hp : p ∈ parabolic R l) :
    (leviDefiningHopfIdeal l).conjugate p = leviDefiningHopfIdeal l ↔ p ∈ levi R l := by
  constructor
  · intro h
    -- Test the conjugate of the generic point `λ(T)`, a point of `Z(λ)` over `R[T;T⁻¹]`.
    have hmem := (CommHopfAlgCat.pointConjugation_mem_conjugate_iff (leviDefiningHopfIdeal l) p
      (CommAlgCat.of R (LaurentPolynomial R)) (genericPoint R l)).mpr (by
        rw [quotientPointsSubgroup_leviDefiningHopfIdeal]
        exact genericPoint_mem_levi l)
    rw [h, quotientPointsSubgroup_leviDefiningHopfIdeal] at hmem
    rw [← constPoint_mapValue_ofId, Algebra.ofId_self, AlgHom.mapValue_id,
      MonoidHom.id_apply] at hmem
    exact (conj_genericPoint_mem_levi_iff l hp).mp hmem
  · intro hz
    refine (HopfIdeal.eq_conjugate_of_forall_mem_iff p fun A x => ?_).symm
    have hq : AlgHom.mapValue (H := H) (Algebra.ofId R A) p ∈ levi A l :=
      levi_le_comap (Algebra.ofId R A) hz
    rw [quotientPointsSubgroup_leviDefiningHopfIdeal,
      Subgroup.mul_mem_cancel_right _ (inv_mem hq), Subgroup.mul_mem_cancel_left _ hq]

/-- **The normalizer of the dynamic Levi in the dynamic parabolic**, as a stabilizer: the
rational points of `P(λ)` whose conjugation action fixes `Z(λ)` are the rational points of
`Z(λ)`. -/
theorem stabilizer_leviDefiningHopfIdeal_inf_parabolic (l : H →ₐc[R] LaurentPolynomial R) :
    MulAction.stabilizer (WithConv (H →ₐ[R] R)) (leviDefiningHopfIdeal l) ⊓ parabolic R l =
      levi R l := by
  ext p
  rw [Subgroup.mem_inf, HopfIdeal.mem_stabilizer_iff_conjugate_eq_self]
  exact ⟨fun h => (conjugate_leviDefiningHopfIdeal_eq_self_iff l h.2).mp h.1,
    fun h => ⟨(conjugate_leviDefiningHopfIdeal_eq_self_iff l (levi_le_parabolic h)).mpr h,
      levi_le_parabolic h⟩⟩

/-- A rational point of `U(λ)` fixes `Z(λ)` under conjugation only if it is the identity. -/
theorem conjugate_leviDefiningHopfIdeal_eq_self_iff_of_mem_unipotent
    (l : H →ₐc[R] LaurentPolynomial R) {u : WithConv (H →ₐ[R] R)} (hu : u ∈ unipotent R l) :
    (leviDefiningHopfIdeal l).conjugate u = leviDefiningHopfIdeal l ↔ u = 1 := by
  rw [conjugate_leviDefiningHopfIdeal_eq_self_iff l (unipotent_le_parabolic hu)]
  exact ⟨eq_one_of_mem_unipotent_of_mem_levi hu, fun h => h ▸ one_mem _⟩

/-- **The unipotent subgroup acts freely on the conjugates of the Levi.** Distinct rational
points `u` of `U(λ)` give distinct Levi factors `uZ(λ)u⁻¹ = Z(uλu⁻¹)` of `P(λ)`. -/
theorem injOn_conjugate_leviDefiningHopfIdeal (l : H →ₐc[R] LaurentPolynomial R) :
    Set.InjOn (leviDefiningHopfIdeal l).conjugate (unipotent R l) := by
  intro u₁ hu₁ u₂ hu₂ h
  have hfix : (leviDefiningHopfIdeal l).conjugate (u₂⁻¹ * u₁) = leviDefiningHopfIdeal l := by
    rw [HopfIdeal.conjugate_mul, h, HopfIdeal.conjugate_inv_conjugate]
  rw [conjugate_leviDefiningHopfIdeal_eq_self_iff_of_mem_unipotent l
    (mul_mem (inv_mem hu₂) hu₁), inv_mul_eq_one] at hfix
  exact hfix.symm

end HopfIdeal

end BialgHom
