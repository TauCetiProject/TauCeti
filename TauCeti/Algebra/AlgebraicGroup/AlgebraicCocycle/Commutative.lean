/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AlgebraicCocycle.Cohomology
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Abelian
import TauCeti.Algebra.Bialgebra.Hom.Convolution

/-!
# Algebraic 1-cocycles in commutative groups

Let `1 → Lˣ → W → Gal(L/k) → 1` be an extension of groups and let `T` be a commutative affine group
over `k`. Then the algebraic 1-cocycles `(ν, x)` of `W` in `T(L)` form a commutative group: the
product of `(ν, x)` and `(ν', x')` is `(ν ν', x x')`, where `ν ν'` is the pointwise product of
cocharacters, that is, the convolution product of their coordinate maps. The group law descends to
the set `H¹_alg(W, T(L))` of classes. The maps induced by homomorphisms of commutative groups, and
the inflation map from `H¹(Gal(L/k), T(L))`, are homomorphisms.

As conjugation is trivial, the Newton point `ν` is fixed by `Gal(L/k)`.

## Main definitions

* `TauCeti.AlgebraicCocycle.instCommGroup`, `TauCeti.AlgebraicH1.instCommGroup`: the group
  structures on algebraic 1-cocycles and on their classes.
* `TauCeti.AlgebraicCocycle.toCrossedCocycleHom`: the underlying 1-cocycle of `W` in `T(L)` as a
  homomorphism.
* `TauCeti.AlgebraicCocycle.newtonPointHom`: the Newton point of an algebraic 1-cocycle, as a
  homomorphism to the cocharacters.
* `TauCeti.AlgebraicH1.orbitCon`: the relation of lying in the same orbit of `T(L)`, as a congruence
  relation on the group of algebraic 1-cocycles.
* `TauCeti.AlgebraicH1.mkHom`: the projection to classes as a homomorphism.
* `TauCeti.AlgebraicCocycle.mapHom`, `TauCeti.AlgebraicH1.mapHom`: functoriality in `T`.
* `TauCeti.AlgebraicH1.newtonPointHom`: the Newton point of a class, as a homomorphism to the
  cocharacters.
* `TauCeti.AlgebraicH1.ofNonabelianH1Hom`: the map from `H¹(Gal(L/k), T(L))` as a homomorphism.

## Main results

* `TauCeti.AlgebraicCocycle.scalarConjCocharacter_newtonPoint`,
  `TauCeti.AlgebraicH1.scalarConjCocharacter_newtonPointHom`: Newton points are fixed by
  `Gal(L/k)`.
* `TauCeti.AlgebraicH1.range_ofNonabelianH1Hom_eq_ker_newtonPointHom`,
  `TauCeti.AlgebraicH1.range_ofNonabelianH1Hom_eq_torsion`: if `Gal(L/k)` is discrete, the classes
  from `H¹(Gal(L/k), T(L))` are those with trivial Newton point. If `Gal(L/k)` is also finite, they
  are the classes of finite order.
* `TauCeti.AlgebraicH1.newtonPointHom_map`: naturality of the Newton point in `T`.

## Implementation notes

The group structure on algebraic 1-cocycles and the homomorphisms `mkHom` and `mapHom` follow the
pattern of those for continuous nonabelian cohomology with commutative coefficients,
`TauCeti.NonabelianH1.instCommGroup` and the declarations around it. The group structure on classes
is Mathlib's group structure on the quotient by the congruence relation `orbitCon`, and
homomorphisms on classes are obtained with `Con.lift`.

## References

* R. E. Kottwitz, *B(G) for all local and global fields*, arXiv:1401.5728 (2014), §§2.3–2.4.
-/

public section

open TauCeti.GaloisPoints WithConv
open scoped TensorProduct

namespace TauCeti

section Defs

variable {k L W : Type*} [CommSemiring k] [CommSemiring L] [Algebra k L] [Group W]
  {S : GroupExtension Lˣ W (L ≃ₐ[k] L)} {H H' : Type*} [CommSemiring H]
  [HopfAlgebra k H] [Coalgebra.IsCocomm k H] [CommSemiring H'] [HopfAlgebra k H']
  [Coalgebra.IsCocomm k H']

namespace AlgebraicCocycle

/-- **The Newton point is Galois-invariant** if the group is commutative. -/
@[simp]
theorem scalarConjCocharacter_newtonPoint (b : AlgebraicCocycle S H) (σ : L ≃ₐ[k] L) :
    b.newtonPoint.scalarConjCocharacter σ = b.newtonPoint := by
  obtain ⟨w, rfl⟩ := S.rightHom_surjective σ
  simpa using b.apply_smul_scalarConjCocharacter w

/-- The product `(ν ν', x x')` of algebraic 1-cocycles in a commutative group. -/
noncomputable instance instMul : Mul (AlgebraicCocycle S H) where
  mul b b' :=
    { newtonPoint := (toConv b.newtonPoint * toConv b'.newtonPoint).ofConv
      toCrossedCocycle := b.toCrossedCocycle * b'.toCrossedCocycle
      apply_inl z := by simp
      apply_smul_scalarConjCocharacter w := by simp }

@[simp]
theorem newtonPoint_mul (b b' : AlgebraicCocycle S H) :
    (b * b').newtonPoint = (toConv b.newtonPoint * toConv b'.newtonPoint).ofConv :=
  (rfl)

@[simp]
theorem toCrossedCocycle_mul (b b' : AlgebraicCocycle S H) :
    (b * b').toCrossedCocycle = b.toCrossedCocycle * b'.toCrossedCocycle :=
  (rfl)

/-- The inverse `(ν⁻¹, x⁻¹)` of an algebraic 1-cocycle in a commutative group. -/
noncomputable instance instInv : Inv (AlgebraicCocycle S H) where
  inv b :=
    { newtonPoint := b.newtonPoint.oppositeCocharacter
      toCrossedCocycle := b.toCrossedCocycle⁻¹
      apply_inl z := by simp
      apply_smul_scalarConjCocharacter w := by simp }

@[simp]
theorem newtonPoint_inv (b : AlgebraicCocycle S H) :
    b⁻¹.newtonPoint = b.newtonPoint.oppositeCocharacter :=
  (rfl)

@[simp]
theorem toCrossedCocycle_inv (b : AlgebraicCocycle S H) :
    b⁻¹.toCrossedCocycle = b.toCrossedCocycle⁻¹ :=
  (rfl)

/-- The algebraic 1-cocycles in a commutative group form a commutative group. -/
noncomputable instance instCommGroup : CommGroup (AlgebraicCocycle S H) where
  mul_assoc _ _ _ := AlgebraicCocycle.ext (by simp [mul_assoc]) (mul_assoc ..)
  one_mul _ := AlgebraicCocycle.ext (by simp) (by simp)
  mul_one _ := AlgebraicCocycle.ext (by simp) (by simp)
  inv_mul_cancel _ := AlgebraicCocycle.ext (by simp) (by simp)
  mul_comm _ _ := AlgebraicCocycle.ext (by simp [mul_comm]) (mul_comm ..)

variable (S H) in
/-- The underlying 1-cocycle of `W` in `T(L)`, as a homomorphism. -/
def toCrossedCocycleHom : AlgebraicCocycle S H →* CrossedCocycle
    ((MulDistribMulAction.toMulAut (L ≃ₐ[k] L) (GaloisPoints k H L)).comp S.rightHom) where
  toFun := toCrossedCocycle
  map_one' := toCrossedCocycle_one
  map_mul' := toCrossedCocycle_mul

@[simp]
theorem toCrossedCocycleHom_apply (b : AlgebraicCocycle S H) :
    toCrossedCocycleHom S H b = b.toCrossedCocycle :=
  (rfl)

@[simp]
theorem toCrossedCocycle_div (b b' : AlgebraicCocycle S H) :
    (b / b').toCrossedCocycle = b.toCrossedCocycle / b'.toCrossedCocycle :=
  map_div (toCrossedCocycleHom S H) b b'

@[simp]
theorem toCrossedCocycle_pow (b : AlgebraicCocycle S H) (n : ℕ) :
    (b ^ n).toCrossedCocycle = b.toCrossedCocycle ^ n :=
  map_pow (toCrossedCocycleHom S H) b n

@[simp]
theorem toCrossedCocycle_zpow (b : AlgebraicCocycle S H) (n : ℤ) :
    (b ^ n).toCrossedCocycle = b.toCrossedCocycle ^ n :=
  map_zpow (toCrossedCocycleHom S H) b n

@[simp]
theorem newtonPoint_div (b b' : AlgebraicCocycle S H) :
    (b / b').newtonPoint =
      (toConv b.newtonPoint * toConv b'.newtonPoint.oppositeCocharacter).ofConv := by
  rw [div_eq_mul_inv, newtonPoint_mul, newtonPoint_inv]

variable (S H) in
/-- The Newton point of an algebraic 1-cocycle, as a homomorphism to the cocharacters. -/
def newtonPointHom : AlgebraicCocycle S H →* WithConv (L ⊗[k] H →ₐc[L] LaurentPolynomial L) where
  toFun b := toConv b.newtonPoint
  map_one' := by rw [newtonPoint_one, toConv_ofConv]
  map_mul' b b' := by rw [newtonPoint_mul, toConv_ofConv]

@[simp]
theorem newtonPointHom_apply (b : AlgebraicCocycle S H) :
    newtonPointHom S H b = toConv b.newtonPoint :=
  (rfl)

@[simp]
theorem newtonPoint_pow (b : AlgebraicCocycle S H) (n : ℕ) :
    (b ^ n).newtonPoint = b.newtonPoint.powCocharacter n :=
  WithConv.toConv_injective <| by simpa using map_pow (newtonPointHom S H) b n

@[simp]
theorem newtonPoint_zpow (b : AlgebraicCocycle S H) (n : ℤ) :
    (b ^ n).newtonPoint = b.newtonPoint.powCocharacter n := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, newtonPoint_pow]
  · rw [zpow_neg, zpow_natCast, newtonPoint_inv, newtonPoint_pow, ← BialgHom.powCocharacter_neg_one,
      BialgHom.powCocharacter_powCocharacter, mul_neg_one]

/-- For a point `g` of a commutative group, `(g • b) * b' = g • (b * b')`. -/
instance instIsScalarTower :
    IsScalarTower (GaloisPoints k H L) (AlgebraicCocycle S H) (AlgebraicCocycle S H) where
  smul_assoc g b b' := AlgebraicCocycle.ext (by simp) (CrossedCocycle.ext fun w ↦ by
    simp only [smul_eq_mul, toCrossedCocycle_mul, toCrossedCocycle_smul,
      CrossedCocycle.mul_apply, CrossedCocycle.smul_apply]
    rw [mul_right_comm, mul_assoc g])

/-- For a point `g` of a commutative group, `b * (g • b') = g • (b * b')`. -/
instance instSMulCommClass :
    SMulCommClass (GaloisPoints k H L) (AlgebraicCocycle S H) (AlgebraicCocycle S H) :=
  .of_commMonoid _ _ _

/-- Functoriality is compatible with products. -/
@[simp]
protected theorem map_mul (φ : H' →ₐc[k] H) (b b' : AlgebraicCocycle S H) :
    (b * b').map φ = b.map φ * b'.map φ :=
  AlgebraicCocycle.ext (by
    have h := map_mul (BialgHom.convPrecomp (LaurentPolynomial L)
      (Bialgebra.TensorProduct.map (BialgHom.id L L) φ)) (toConv b.newtonPoint)
        (toConv b'.newtonPoint)
    simpa using congrArg ofConv h) (CrossedCocycle.ext fun w ↦ by simp)

variable (S) in
/-- The map on algebraic 1-cocycles of a homomorphism of commutative groups over `k`, given by its
coordinate map `φ`, as a homomorphism. -/
noncomputable def mapHom (φ : H' →ₐc[k] H) : AlgebraicCocycle S H →* AlgebraicCocycle S H' where
  toFun := map φ
  map_one' := map_one φ
  map_mul' := AlgebraicCocycle.map_mul φ

@[simp]
theorem mapHom_apply (φ : H' →ₐc[k] H) (b : AlgebraicCocycle S H) : mapHom S φ b = b.map φ :=
  (rfl)

/-- Inflation from `Gal(L/k)` is compatible with products. -/
@[simp]
theorem inflate_mul
    (c d : CrossedCocycle (MulDistribMulAction.toMulAut (L ≃ₐ[k] L) (GaloisPoints k H L))) :
    inflate S (c * d) = inflate S c * inflate S d :=
  AlgebraicCocycle.ext (by simp [trivialCocharacter]) (CrossedCocycle.ext fun w ↦ by simp)

end AlgebraicCocycle

namespace AlgebraicH1

variable (S H) in
/-- For a commutative group, lying in the same orbit of `T(L)` is a congruence relation on the group
of algebraic 1-cocycles. By definition, `AlgebraicH1 S H` is the quotient by this relation. -/
noncomputable def orbitCon : Con (AlgebraicCocycle S H) where
  __ := MulAction.orbitRel (GaloisPoints k H L) (AlgebraicCocycle S H)
  mul' := by
    rintro _ b _ b' ⟨g, rfl⟩ ⟨g', rfl⟩
    exact ⟨g * g', (smul_mul_smul_comm g b g' b').symm⟩

/-- Two algebraic 1-cocycles are related by `orbitCon` exactly when they have the same class. -/
@[simp]
theorem orbitCon_iff {b b' : AlgebraicCocycle S H} : orbitCon S H b b' ↔ mk b = mk b' := by
  rw [← quotientMk_eq_mk, ← quotientMk_eq_mk]
  exact (orbitCon S H).eq.symm

/-- The classes of algebraic 1-cocycles in a commutative group form a commutative group, the
quotient of the group of algebraic 1-cocycles by a congruence relation. -/
noncomputable instance instCommGroup : CommGroup (AlgebraicH1 S H) :=
  inferInstanceAs (CommGroup (orbitCon S H).Quotient)

variable (S H) in
/-- The projection from algebraic 1-cocycles in a commutative group to their classes, as a
homomorphism. -/
noncomputable def mkHom : AlgebraicCocycle S H →* AlgebraicH1 S H :=
  (orbitCon S H).mk'

@[simp]
theorem mkHom_apply (b : AlgebraicCocycle S H) : mkHom S H b = mk b :=
  quotientMk_eq_mk b

/-- The class of a product is the product of the classes. -/
@[simp]
theorem mk_mul (b b' : AlgebraicCocycle S H) : mk (b * b') = mk b * mk b' := by
  simp only [← mkHom_apply, map_mul]

/-- The class of the inverse is the inverse of the class. -/
@[simp]
theorem mk_inv (b : AlgebraicCocycle S H) : mk b⁻¹ = (mk b)⁻¹ := by
  simp only [← mkHom_apply, map_inv]

/-- The class of a quotient is the quotient of the classes. -/
@[simp]
theorem mk_div (b b' : AlgebraicCocycle S H) : mk (b / b') = mk b / mk b' := by
  simp only [← mkHom_apply, map_div]

/-- The class of a power is the power of the class. -/
@[simp]
theorem mk_pow (b : AlgebraicCocycle S H) (n : ℕ) : mk (b ^ n) = mk b ^ n := by
  simp only [← mkHom_apply, map_pow]

/-- The class of an integral power is the power of the class. -/
@[simp]
theorem mk_zpow (b : AlgebraicCocycle S H) (n : ℤ) : mk (b ^ n) = mk b ^ n := by
  simp only [← mkHom_apply, map_zpow]

variable (S) in
/-- The map `H¹_alg(W, T(L)) → H¹_alg(W, T'(L))` of a homomorphism `T → T'` of commutative groups
over `k`, given by its coordinate map `φ`, as a homomorphism. -/
noncomputable def mapHom (φ : H' →ₐc[k] H) : AlgebraicH1 S H →* AlgebraicH1 S H' :=
  (orbitCon S H).lift ((mkHom S H').comp (AlgebraicCocycle.mapHom S φ)) <| by
    rintro _ b ⟨g, rfl⟩
    simp [Con.ker_rel]

@[simp]
theorem mapHom_apply (φ : H' →ₐc[k] H) (x : AlgebraicH1 S H) : mapHom S φ x = map φ x := by
  induction x using induction_on with | _ b
  rw [← mkHom_apply]
  exact ((orbitCon S H).lift_mk' _ b).trans (by simp)

/-- Functoriality is compatible with products of classes. -/
@[simp]
protected theorem map_mul (φ : H' →ₐc[k] H) (x y : AlgebraicH1 S H) :
    map φ (x * y) = map φ x * map φ y := by
  simp only [← mapHom_apply, _root_.map_mul]

variable (S H) in
/-- **The Newton point of a class** for a commutative group. It is a cocharacter, and not only a
conjugacy class of cocharacters, and it is multiplicative in the class. -/
noncomputable def newtonPointHom :
    AlgebraicH1 S H →* WithConv (L ⊗[k] H →ₐc[L] LaurentPolynomial L) :=
  (orbitCon S H).lift (AlgebraicCocycle.newtonPointHom S H) <| by
    rintro _ b ⟨g, rfl⟩
    simp [Con.ker_rel]

@[simp]
theorem newtonPointHom_mk (b : AlgebraicCocycle S H) :
    newtonPointHom S H (mk b) = toConv b.newtonPoint := by
  rw [← mkHom_apply]
  exact (orbitCon S H).lift_mk' _ b

/-- The Newton point of the inverse of a class is the opposite cocharacter. This is the inverse for
the convolution product, but the instance on morphisms of bialgebras is only a `CommMonoid`, so
`map_inv` does not apply. -/
@[simp]
theorem newtonPointHom_inv (x : AlgebraicH1 S H) :
    newtonPointHom S H x⁻¹ = toConv (newtonPointHom S H x).ofConv.oppositeCocharacter := by
  induction x using induction_on
  rw [← mk_inv, newtonPointHom_mk, newtonPointHom_mk, AlgebraicCocycle.newtonPoint_inv,
    ofConv_toConv]

@[simp]
theorem newtonPointHom_div (x y : AlgebraicH1 S H) :
    newtonPointHom S H (x / y) =
      newtonPointHom S H x * toConv (newtonPointHom S H y).ofConv.oppositeCocharacter := by
  rw [div_eq_mul_inv, map_mul, newtonPointHom_inv]

@[simp]
theorem newtonPointHom_zpow (x : AlgebraicH1 S H) (n : ℤ) :
    newtonPointHom S H (x ^ n) = toConv ((newtonPointHom S H x).ofConv.powCocharacter n) := by
  induction x using induction_on
  rw [← mk_zpow, newtonPointHom_mk, newtonPointHom_mk, AlgebraicCocycle.newtonPoint_zpow,
    ofConv_toConv]

/-- **The Newton point of a class is Galois-invariant** if the group is commutative. -/
@[simp]
theorem scalarConjCocharacter_newtonPointHom (σ : L ≃ₐ[k] L) (x : AlgebraicH1 S H) :
    (newtonPointHom S H x).ofConv.scalarConjCocharacter σ = (newtonPointHom S H x).ofConv := by
  induction x using induction_on
  rw [newtonPointHom_mk, ofConv_toConv, AlgebraicCocycle.scalarConjCocharacter_newtonPoint]

/-- **Naturality of the Newton point**: a homomorphism of commutative groups over `k`, given by its
coordinate map `φ`, carries the Newton point of a class to that of its image. -/
@[simp]
theorem newtonPointHom_map (φ : H' →ₐc[k] H) (x : AlgebraicH1 S H) :
    newtonPointHom S H' (map φ x) = toConv ((newtonPointHom S H x).ofConv.comp
      (Bialgebra.TensorProduct.map (BialgHom.id L L) φ)) := by
  induction x using induction_on
  rw [map_mk, newtonPointHom_mk, newtonPointHom_mk, AlgebraicCocycle.newtonPoint_map, ofConv_toConv]

/-- The Newton map sends a class to the conjugacy class of its Newton point, which has only one
element. -/
theorem newtonPoint_eq_quotientMk_newtonPointHom (x : AlgebraicH1 S H) :
    x.newtonPoint = Quotient.mk _ (newtonPointHom S H x).ofConv := by
  induction x using induction_on
  rw [newtonPoint_mk, newtonPointHom_mk, ofConv_toConv]

variable (S H) in
/-- If `Gal(L/k)` is trivial, for instance if `L = k`, a class in a commutative group is the same as
its Newton point. -/
theorem newtonPointHom_bijective [Subsingleton (L ≃ₐ[k] L)] :
    Function.Bijective (newtonPointHom S H) := by
  refine ⟨fun x y h ↦ ?_, fun ν ↦ ⟨mk (.ofCocharacter ν.ofConv), by simp⟩⟩
  induction x using induction_on; induction y using induction_on
  rw [newtonPointHom_mk, newtonPointHom_mk, WithConv.toConv_injective.eq_iff] at h
  exact congrArg mk (AlgebraicCocycle.newtonPoint_bijective.injective h)

end AlgebraicH1

end Defs

namespace AlgebraicH1

variable {k L W : Type*} [Field k] [Field L] [Algebra k L] [Group W]
  {S : GroupExtension Lˣ W (L ≃ₐ[k] L)} {H : Type*} [CommSemiring H] [HopfAlgebra k H]
  [Coalgebra.IsCocomm k H]

/-- The map from Galois cohomology is compatible with products. -/
@[simp]
theorem ofNonabelianH1_mul (x y : NonabelianH1 (L ≃ₐ[k] L) (GaloisPoints k H L)) :
    (ofNonabelianH1 (x * y) : AlgebraicH1 S H) = ofNonabelianH1 x * ofNonabelianH1 y := by
  obtain ⟨c, rfl⟩ := NonabelianH1.mk_surjective x
  obtain ⟨d, rfl⟩ := NonabelianH1.mk_surjective y
  rw [← NonabelianH1.mk_mul, ofNonabelianH1_mk, ofNonabelianH1_mk, ofNonabelianH1_mk, ← mk_mul,
    ← AlgebraicCocycle.inflate_mul]
  exact congrArg _ (congrArg _ (CrossedCocycle.ext fun σ ↦ by simp))

variable (S H) in
/-- The map `H¹(Gal(L/k), T(L)) → H¹_alg(W, T(L))` for a commutative group `T`, as a
homomorphism. -/
noncomputable def ofNonabelianH1Hom :
    NonabelianH1 (L ≃ₐ[k] L) (GaloisPoints k H L) →* AlgebraicH1 S H where
  toFun := ofNonabelianH1
  map_one' := ofNonabelianH1_one S H
  map_mul' := ofNonabelianH1_mul

@[simp]
theorem ofNonabelianH1Hom_apply (x : NonabelianH1 (L ≃ₐ[k] L) (GaloisPoints k H L)) :
    ofNonabelianH1Hom S H x = ofNonabelianH1 x :=
  (rfl)

/-- The classes from Galois cohomology have trivial Newton point. -/
@[simp]
theorem newtonPointHom_ofNonabelianH1 (x : NonabelianH1 (L ≃ₐ[k] L) (GaloisPoints k H L)) :
    newtonPointHom S H (ofNonabelianH1 x) = 1 := by
  obtain ⟨c, rfl⟩ := NonabelianH1.mk_surjective x
  rw [ofNonabelianH1_mk, newtonPointHom_mk, AlgebraicCocycle.newtonPoint_inflate]

/-- **The kernel of the Newton map is Galois cohomology** if `Gal(L/k)` is discrete, for instance if
`L/k` is a finite extension. -/
theorem range_ofNonabelianH1Hom_eq_ker_newtonPointHom [DiscreteTopology (L ≃ₐ[k] L)] :
    (ofNonabelianH1Hom S H).range = (newtonPointHom S H).ker := by
  ext x
  simp only [MonoidHom.mem_range, ofNonabelianH1Hom_apply, MonoidHom.mem_ker]
  rw [← Set.mem_range, mem_range_ofNonabelianH1_iff, newtonPoint_eq_quotientMk_newtonPointHom,
    quotientMk_eq_quotientMk_trivialCocharacter_iff, ← WithConv.ofConv_injective.eq_iff]

/-- **The classes from Galois cohomology are the classes of finite order** if `Gal(L/k)` is finite
and discrete, for instance if `L/k` is a finite extension. -/
theorem range_ofNonabelianH1Hom_eq_torsion [Finite (L ≃ₐ[k] L)] [DiscreteTopology (L ≃ₐ[k] L)] :
    (ofNonabelianH1Hom S H).range = CommGroup.torsion (AlgebraicH1 S H) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact (ofNonabelianH1Hom S H).isOfFinOrder (NonabelianH1.isOfFinOrder y)
  · intro hx
    obtain ⟨n, hn, hx⟩ := isOfFinOrder_iff_pow_eq_one.mp ((newtonPointHom S H).isOfFinOrder hx)
    rw [range_ofNonabelianH1Hom_eq_ker_newtonPointHom, MonoidHom.mem_ker]
    -- a cocharacter with a trivial nonzero power is trivial
    refine WithConv.ofConv_injective <|
      BialgHom.powCocharacter_left_injective (Int.natCast_ne_zero.mpr hn.ne') <|
        WithConv.toConv_injective ?_
    simp only [BialgHom.toConv_powCocharacter, toConv_ofConv, hx, one_pow]

end AlgebraicH1

end TauCeti
