/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.TwistedConj
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.RationalCocharacter
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.SplitPoints
import TauCeti.GroupTheory.FiniteAbelian.TorsionFree
import TauCeti.RepresentationTheory.Cyclic.CharacterGroup

/-!
# Twisted conjugacy classes of a torus which splits over the coefficient field

Let `L` be a domain over a commutative ring `k`, for instance a field extension, with an
automorphism `σ`, and let `T = Spec H` be an affine group over `k` such that `L ⊗[k] H` is
torsion-free and which becomes diagonalizable over `L`, with character group `X` over `L`. The
automorphism `σ` acts on `X` and on the group `X_* = Hom(X, ℤ)` of cocharacters over `L`.

Let `o : Lˣ → ℤ` be a surjective `σ`-invariant homomorphism, for instance the normalized valuation
of a discretely valued field. A point `b` of `T` with values in `L` has the cocharacter
`χ ↦ o (χ(b))`. If `X` is finitely generated and torsion-free, so that `T` is a torus, and for every
`n ≠ 0` each element of the kernel of `o` has the form `z / σⁿ z`, this file shows that `b` is
determined up to `σ`-conjugacy by the class of this cocharacter in the coinvariants of `σ` on `X_*`,
and that all classes occur. This is Kottwitz's description of the `σ`-conjugacy classes of an
unramified torus.

The average of the cocharacter of `b` over its orbit under `σ` is a rational cocharacter which
depends only on the class of `b`. It is the *Newton cocharacter* of the class.

## Main definitions

* `TauCeti.MultiplicativeType.cocharacterOfPoint`: the homomorphism from `T(A)` to `X_*` given by a
  homomorphism `Aˣ → ℤ`, for an `L`-algebra `A`, for instance `A = L`.
* `TauCeti.MultiplicativeType.pointOfCocharacter`: the point `λ(u)` of `T`, for `λ` in `X_*` and `u`
  in `Aˣ`.
* `TauCeti.MultiplicativeType.twistedConjClassesEquivCoinvariants`: the bijection from the
  `σ`-conjugacy classes of `T(L)` to the coinvariants of `σ` on `X_*`.
* `TauCeti.MultiplicativeType.newtonCocharacter`: the Newton cocharacter of a `σ`-conjugacy class.

## Main results

* `TauCeti.MultiplicativeType.toAdd_cocharacterOfPoint_mapValue_semilinear`,
  `TauCeti.MultiplicativeType.toAdd_cocharacterOfPoint_mapValue`,
  `TauCeti.MultiplicativeType.toAdd_cocharacterOfPoint_mapValue_gal`: equivariance of the
  cocharacter of a point under a homomorphism `f : A → B` which is semilinear over an automorphism
  of `L`, under an automorphism of `L`, and under an automorphism of an extension of a normal
  splitting field. The homomorphisms `o : Aˣ → ℤ` and `o' : Bˣ → ℤ` that define the cocharacters
  must satisfy `o' ∘ f = o` on `Aˣ`. If `A = B` and `o' = o`, this says that `o` is invariant under
  `f`.
* `TauCeti.MultiplicativeType.rationalCocharacterRepresentation_newtonCocharacter`: Newton
  cocharacters are invariant under `σ`.
* `TauCeti.MultiplicativeType.newtonCocharacter_twistedConjClassesEquivCoinvariants_symm_mk`: the
  Newton cocharacter of the class that corresponds to `λ` is the average of `λ`.
* `TauCeti.MultiplicativeType.twistedConjClassesEquivCoinvariants_mapDomain`,
  `TauCeti.MultiplicativeType.newtonCocharacter_mapDomain`: the bijection and the Newton cocharacter
  are natural in the group.
* `TauCeti.MultiplicativeType.twistedConjClasses_mk_eq_mk_iff_of_smul_eq_inv`,
  `TauCeti.MultiplicativeType.newtonCocharacter_eq_zero_of_smul_eq_inv`: if `σ` acts on `X` by
  inversion, the classes are determined by their cocharacters modulo `2`, and all Newton
  cocharacters vanish.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), 201–220,
  Section 2.
* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997),
  255–339, Section 4.
-/

public section

open Function Representation WithConv
open MonoidHom (commutatorMap)
open scoped TensorProduct

namespace TauCeti.MultiplicativeType

section Semiring

variable {k L H : Type*} [CommSemiring k] [CommRing L] [NoZeroDivisors L] [Algebra k L]
  [CommSemiring H] [HopfAlgebra k H] [Module.IsTorsionFree L (L ⊗[k] H)]
  (hsplit : SplitsOver k L H)

section Points

variable {A : Type*} [CommSemiring A] [Algebra L A] [Algebra k A] [IsScalarTower k L A]

/-- The point `λ(u)` of a group which is diagonalizable over `L`, for a cocharacter `λ` over `L` and
a unit `u` of an `L`-algebra `A`, for instance `A = L`. The character `χ` takes the value `u ^ λ(χ)`
there. -/
noncomputable def pointOfCocharacter (u : Aˣ) :
    Multiplicative (CocharacterGroup k L H) →* WithConv (H →ₐ[k] A) :=
  (splitPointsMulEquiv A hsplit).symm.toMonoidHom.comp (MonoidHom.ofIntDual u)

@[simp]
theorem splitPointsMulEquiv_pointOfCocharacter (u : Aˣ)
    (l : Multiplicative (CocharacterGroup k L H)) :
    splitPointsMulEquiv A hsplit (pointOfCocharacter hsplit u l) = MonoidHom.ofIntDual u l := by
  rw [pointOfCocharacter, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply]

/-- The character `χ` takes the value `u ^ λ(χ)` at the point `λ(u)`. -/
@[simp]
theorem liftEquiv_pointOfCocharacter (u : Aˣ) (l : CocharacterGroup k L H)
    (χ : CharacterGroup k L H) :
    AlgHom.liftEquiv k L H A (pointOfCocharacter hsplit u (.ofAdd l)).ofConv χ.val =
      ((u ^ l (.ofMul χ) : Aˣ) : A) := by
  rw [← val_splitPointsMulEquiv_apply A hsplit, splitPointsMulEquiv_pointOfCocharacter,
    MonoidHom.ofIntDual_apply_apply, toAdd_ofAdd]

variable (o : Aˣ →* Multiplicative ℤ)

/-- The cocharacter `χ ↦ o (χ(b))` over `L` of a point `b`, with values in an `L`-algebra `A`, of a
group which is diagonalizable over `L`, for a homomorphism `o : Aˣ → ℤ`, such as a normalized
valuation. -/
noncomputable def cocharacterOfPoint :
    WithConv (H →ₐ[k] A) →* Multiplicative (CocharacterGroup k L H) :=
  (MonoidHom.toIntDual o).comp (splitPointsMulEquiv A hsplit).toMonoidHom

theorem cocharacterOfPoint_apply (b : WithConv (H →ₐ[k] A)) :
    cocharacterOfPoint hsplit o b = MonoidHom.toIntDual o (splitPointsMulEquiv A hsplit b) :=
  (rfl)

@[simp]
theorem toAdd_cocharacterOfPoint_apply_ofMul (b : WithConv (H →ₐ[k] A))
    (χ : CharacterGroup k L H) :
    (cocharacterOfPoint hsplit o b).toAdd (.ofMul χ) =
      (o (splitPointsMulEquiv A hsplit b χ)).toAdd :=
  MonoidHom.toAdd_toIntDual_apply_ofMul o _ χ

variable {o}

/-- If `o u = 1`, the cocharacter of the point `λ(u)` is `λ`. -/
theorem cocharacterOfPoint_pointOfCocharacter {u : Aˣ} (hu : o u = .ofAdd 1)
    (l : Multiplicative (CocharacterGroup k L H)) :
    cocharacterOfPoint hsplit o (pointOfCocharacter hsplit u l) = l := by
  rw [cocharacterOfPoint_apply, splitPointsMulEquiv_pointOfCocharacter,
    MonoidHom.toIntDual_ofIntDual hu]

/-- If `o` is surjective, every cocharacter is the cocharacter of a point. -/
theorem cocharacterOfPoint_surjective (hsurj : Surjective o) :
    Surjective (cocharacterOfPoint hsplit o) :=
  (MonoidHom.toIntDual_surjective hsurj).comp (splitPointsMulEquiv A hsplit).surjective

variable {B : Type*} [CommSemiring B] [Algebra L B] [Algebra k B] [IsScalarTower k L B]
  {σ : L ≃ₐ[k] L} {f : A →ₐ[k] B} (hf : ∀ x, f (algebraMap L A x) = algebraMap L B (σ x))

include hf

/-- Let `f` be a semilinear homomorphism from `A` to `B` over the automorphism `σ` of `L`. If
`o' ∘ f = o` on `Aˣ`, for instance if `B = A` and `o' = o` is invariant under `f`, the cocharacter
of `f(b)` for `o'` is the image under `σ` of the cocharacter of `b` for `o`. -/
theorem toAdd_cocharacterOfPoint_mapValue_semilinear {o' : Bˣ →* Multiplicative ℤ}
    (ho : o'.comp (Units.map (f : A →* B)) = o) (b : WithConv (H →ₐ[k] A)) :
    (cocharacterOfPoint hsplit o' (AlgHom.mapValue f b)).toAdd =
      cocharacterAut H σ (cocharacterOfPoint hsplit o b).toAdd := by
  rw [cocharacterOfPoint_apply, cocharacterOfPoint_apply,
    splitPointsMulEquiv_mapValue_semilinear hsplit σ f hf, MonoidHom.toAdd_toIntDual_conjComp ho,
    cocharacterAut_def]

/-- Let `f` be a semilinear homomorphism from `A` to `B` over the automorphism `σ` of `L`. The image
under `f` of the point `λ(u)` is the point `(σ λ)(f u)`. -/
theorem mapValue_pointOfCocharacter_semilinear (u : Aˣ) (l : CocharacterGroup k L H) :
    AlgHom.mapValue f (pointOfCocharacter hsplit u (.ofAdd l)) =
      pointOfCocharacter hsplit (Units.map (f : A →* B) u) (.ofAdd (cocharacterAut H σ l)) := by
  apply (splitPointsMulEquiv B hsplit).injective
  rw [splitPointsMulEquiv_mapValue_semilinear hsplit σ f hf, splitPointsMulEquiv_pointOfCocharacter,
    splitPointsMulEquiv_pointOfCocharacter, MonoidHom.conjComp_ofIntDual, cocharacterAut_def]

end Points

variable {o : Lˣ →* Multiplicative ℤ} {σ : L ≃ₐ[k] L}

/-- If `o` is `σ`-invariant, the cocharacter of `σ(b)` is the image under `σ` of that of `b`. -/
theorem toAdd_cocharacterOfPoint_mapValue (ho : o.comp (Units.map (σ : L →* L)) = o)
    (b : WithConv (H →ₐ[k] L)) :
    (cocharacterOfPoint hsplit o (AlgHom.mapValue (σ : L →ₐ[k] L) b)).toAdd =
      cocharacterAut H σ (cocharacterOfPoint hsplit o b).toAdd :=
  -- `σ` defines the same map on `L` as an algebra isomorphism and as an algebra homomorphism.
  toAdd_cocharacterOfPoint_mapValue_semilinear hsplit (fun _ ↦ rfl) ho b

/-- The image under `σ` of the point `λ(u)` is the point `(σ λ)(σ u)`. -/
theorem mapValue_pointOfCocharacter (σ : L ≃ₐ[k] L) (u : Lˣ) (l : CocharacterGroup k L H) :
    AlgHom.mapValue (σ : L →ₐ[k] L) (pointOfCocharacter hsplit u (.ofAdd l)) =
      pointOfCocharacter hsplit (Units.map (σ : L →* L) u) (.ofAdd (cocharacterAut H σ l)) :=
  -- `σ` defines the same map on `L` as an algebra isomorphism and as an algebra homomorphism.
  mapValue_pointOfCocharacter_semilinear hsplit (fun _ ↦ rfl) u l

/-- The twisted norm of a cocharacter evaluated at a fixed unit is the orbit sum evaluated
at that unit. The formula holds for arbitrary lengths, including zero. -/
theorem twistedNorm_pointOfCocharacter {u : Lˣ}
    (hu : Units.map (σ : L →* L) u = u) (n : ℕ) (l : CocharacterGroup k L H) :
    (AlgHom.mapValue (σ : L →ₐ[k] L)).twistedNorm n (pointOfCocharacter hsplit u (.ofAdd l)) =
      pointOfCocharacter hsplit u
        (.ofAdd (∑ i ∈ Finset.range n, (cocharacterAut H σ)^[i] l)) := by
  have h : Semiconj (fun m ↦ pointOfCocharacter hsplit u (.ofAdd m)) (cocharacterAut H σ)
      (AlgHom.mapValue (σ : L →ₐ[k] L)) := fun m ↦ by
    rw [mapValue_pointOfCocharacter, hu]
  rw [← MonoidHom.map_twistedNorm (pointOfCocharacter hsplit u)
    (τ := (cocharacterAut H σ).toMultiplicative.toMonoidHom) (τ' := AlgHom.mapValue (σ : L →ₐ[k] L))
    h, MonoidHom.twistedNorm_eq_prod_iterate, ofAdd_sum]
  rfl

section Map

variable {H' : Type*} [CommSemiring H'] [HopfAlgebra k H'] [Module.IsTorsionFree L (L ⊗[k] H')]
  (hsplit' : SplitsOver k L H') (φ : H →ₐc[k] H')
  {A : Type*} [CommSemiring A] [Algebra L A] [Algebra k A] [IsScalarTower k L A]

/-- **Naturality of the cocharacter of a point.** The cocharacter of the image `b ∘ φ` of a point
`b` is the image of the cocharacter of `b`. -/
theorem toAdd_cocharacterOfPoint_mapDomain (o : Aˣ →* Multiplicative ℤ)
    (b : WithConv (H' →ₐ[k] A)) :
    (cocharacterOfPoint hsplit o (BialgHom.mapDomain φ b)).toAdd =
      cocharacterMap L φ (cocharacterOfPoint hsplit' o b).toAdd := by
  rw [cocharacterOfPoint_apply, cocharacterOfPoint_apply,
    splitPointsMulEquiv_mapDomain A hsplit hsplit', MonoidHom.toAdd_toIntDual_comp,
    cocharacterMap_def]

/-- The image of the point `λ(u)` under a homomorphism of groups is the point `λ'(u)` for the image
`λ'` of `λ`. -/
theorem mapDomain_pointOfCocharacter (u : Aˣ) (l : CocharacterGroup k L H') :
    BialgHom.mapDomain φ (pointOfCocharacter hsplit' u (.ofAdd l)) =
      pointOfCocharacter hsplit u (.ofAdd (cocharacterMap L φ l)) := by
  apply (splitPointsMulEquiv A hsplit).injective
  rw [splitPointsMulEquiv_mapDomain A hsplit hsplit', splitPointsMulEquiv_pointOfCocharacter,
    splitPointsMulEquiv_pointOfCocharacter, MonoidHom.ofIntDual_comp, cocharacterMap_def]

end Map

end Semiring

section Normal

variable {k M L H : Type*} [Field k] [Field M] [Field L] [CommSemiring H] [HopfAlgebra k H]
  [Algebra k M] [Algebra k L] [Algebra M L] [IsScalarTower k M L] [Normal k M]
  (hsplit : SplitsOver k M H) {o : Lˣ →* Multiplicative ℤ} {g : Gal(L/k)}

/-- **Galois equivariance of the cocharacter of a point.** Let `g` be an automorphism of an
extension `L` of a normal splitting field `M`. If `o' ∘ g = o` on `Lˣ`, for instance if `o' = o` is
invariant under `g`, the cocharacter over `M` of `g(b)` for `o'` is the image under the restriction
of `g` to `M` of the cocharacter of `b` for `o`. -/
theorem toAdd_cocharacterOfPoint_mapValue_gal {o' : Lˣ →* Multiplicative ℤ}
    (ho : o'.comp (Units.map (g : L →* L)) = o) (b : WithConv (H →ₐ[k] L)) :
    (cocharacterOfPoint hsplit o' (AlgHom.mapValue (g : L →ₐ[k] L) b)).toAdd =
      cocharacterRepresentation k M H (AlgEquiv.restrictNormalHom M g)
        (cocharacterOfPoint hsplit o b).toAdd := by
  rw [← cocharacterAut_apply]
  -- `g` defines the same map on `L` as an algebra isomorphism and as an algebra homomorphism.
  exact toAdd_cocharacterOfPoint_mapValue_semilinear hsplit
    (fun x ↦ (AlgEquiv.restrictNormal_commutes g M x).symm) ho b

/-- The cocharacter over a normal splitting field `M` of the quotient `g(b) / b`, for an
automorphism `g` of an extension `L` of `M` that preserves `o`. -/
theorem toAdd_cocharacterOfPoint_mapValue_gal_div (ho : o.comp (Units.map (g : L →* L)) = o)
    (b : WithConv (H →ₐ[k] L)) :
    (cocharacterOfPoint hsplit o (AlgHom.mapValue (g : L →ₐ[k] L) b / b)).toAdd =
      cocharacterRepresentation k M H (AlgEquiv.restrictNormalHom M g)
        (cocharacterOfPoint hsplit o b).toAdd - (cocharacterOfPoint hsplit o b).toAdd := by
  rw [map_div, toAdd_div, toAdd_cocharacterOfPoint_mapValue_gal hsplit ho]

end Normal

variable {k L H : Type*} [CommRing k] [CommRing L] [IsDomain L] [Algebra k L] [CommRing H]
  [HopfAlgebra k H] [Module.IsTorsionFree L (L ⊗[k] H)] (hsplit : SplitsOver k L H)
  {o : Lˣ →* Multiplicative ℤ} {σ : L ≃ₐ[k] L}

section Classes

variable [Group.FG (CharacterGroup k L H)] [IsMulTorsionFree (CharacterGroup k L H)]
  (ho : o.comp (Units.map (σ : L →* L)) = o) (hsurj : Surjective o)
  (hlang : ∀ n ≠ 0, (o.ker : Set Lˣ) ⊆ Set.range (commutatorMap (Units.map (σ : L →* L))^[n]))

include hsurj hlang in
/-- The map from the `σ`-conjugacy classes to the coinvariants induced by `cocharacterOfPoint` is a
bijection. -/
private theorem bijective_toCoinvariants_cocharacterOfPoint :
    Bijective (MonoidHom.TwistedConjClasses.toCoinvariants (cocharacterOfPoint hsplit o)
      (toAdd_cocharacterOfPoint_mapValue hsplit ho)) := by
  refine ⟨fun c d h ↦ ?_, MonoidHom.TwistedConjClasses.toCoinvariants_surjective _
    (cocharacterOfPoint_surjective hsplit hsurj)⟩
  obtain ⟨b, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ c
  obtain ⟨b', rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ d
  have := Module.free_int_of_isAddTorsionFree (Additive (CharacterGroup k L H))
  obtain ⟨n, hn, hσ⟩ := exists_isPeriodicPt_groupLike H σ
  -- translate to homomorphisms `X →* Lˣ`, where the bijection is known
  rw [MonoidHom.TwistedConjClasses.toCoinvariants_mk,
    MonoidHom.TwistedConjClasses.toCoinvariants_mk, cocharacterOfPoint_apply,
    cocharacterOfPoint_apply, cocharacterAut_def,
    ← MonoidHom.conjCompClassesEquivCoinvariants_mk ho hsurj ⟨n, hσ, hlang n hn⟩,
    ← MonoidHom.conjCompClassesEquivCoinvariants_mk ho hsurj ⟨n, hσ, hlang n hn⟩,
    EmbeddingLike.apply_eq_iff_eq] at h
  apply (MonoidHom.TwistedConjClasses.congr (G' := CharacterGroup k L H →* Lˣ)
    (splitPointsMulEquiv L hsplit) (splitPointsMulEquiv_comp_mapValue_algEquiv hsplit σ)).injective
  rw [MonoidHom.TwistedConjClasses.congr_mk, MonoidHom.TwistedConjClasses.congr_mk, h]

/-- **The `σ`-conjugacy classes of a torus which splits over `L`.** Let `T = Spec H` be an affine
group over `k` which is diagonalizable over `L` and whose group `X` of characters over `L` is
finitely generated and torsion-free. Let `o : Lˣ → ℤ` be a surjective `σ`-invariant homomorphism
such that, for every `n ≠ 0`, each element of its kernel has the form `z / σⁿ z`. Then the
`σ`-conjugacy classes of `T(L)` are in bijection with the coinvariants of `σ` on `Hom(X, ℤ)`, the
class of `b` going to the class of its cocharacter `χ ↦ o (χ(b))`. -/
noncomputable def twistedConjClassesEquivCoinvariants :
    (σ : L →ₐ[k] L).TwistedConjClasses H ≃
      (cocharacterAut H σ).zpowersRepresentation.Coinvariants :=
  .ofBijective _ (bijective_toCoinvariants_cocharacterOfPoint hsplit ho hsurj hlang)

/-- The bijection sends the class of `b` to the class of the cocharacter of `b`. -/
@[simp]
theorem twistedConjClassesEquivCoinvariants_mk (b : WithConv (H →ₐ[k] L)) :
    twistedConjClassesEquivCoinvariants hsplit ho hsurj hlang (.mk _ b) =
      Coinvariants.mk (cocharacterAut H σ).zpowersRepresentation
        (cocharacterOfPoint hsplit o b).toAdd := by
  rw [twistedConjClassesEquivCoinvariants, Equiv.ofBijective_apply,
    MonoidHom.TwistedConjClasses.toCoinvariants_mk]

/-- The class of a twisted norm maps to the length times the class of the cocharacter. -/
theorem twistedConjClassesEquivCoinvariants_mk_twistedNorm (n : ℕ) (b : WithConv (H →ₐ[k] L)) :
    twistedConjClassesEquivCoinvariants hsplit ho hsurj hlang
        (.mk _ ((AlgHom.mapValue (σ : L →ₐ[k] L)).twistedNorm n b)) =
      n • twistedConjClassesEquivCoinvariants hsplit ho hsurj hlang (.mk _ b) :=
  MonoidHom.TwistedConjClasses.toCoinvariants_mk_twistedNorm
    (toAdd_cocharacterOfPoint_mapValue hsplit ho) n b

section IsCocomm

variable [Coalgebra.IsCocomm k H]

/-- The bijection takes products of twisted conjugacy classes to sums of coinvariants. -/
@[simp]
theorem twistedConjClassesEquivCoinvariants_mul (x y : (σ : L →ₐ[k] L).TwistedConjClasses H) :
    twistedConjClassesEquivCoinvariants hsplit ho hsurj hlang (x * y) =
      twistedConjClassesEquivCoinvariants hsplit ho hsurj hlang x +
        twistedConjClassesEquivCoinvariants hsplit ho hsurj hlang y :=
  MonoidHom.TwistedConjClasses.toCoinvariants_mul
    (toAdd_cocharacterOfPoint_mapValue hsplit ho) x y

/-- The trivial class maps to zero in the coinvariants. -/
@[simp]
theorem twistedConjClassesEquivCoinvariants_one :
    twistedConjClassesEquivCoinvariants hsplit ho hsurj hlang 1 = 0 :=
  MonoidHom.TwistedConjClasses.toCoinvariants_one
    (toAdd_cocharacterOfPoint_mapValue hsplit ho)

/-- The classification of twisted conjugacy classes by coinvariants as a group isomorphism. -/
noncomputable def twistedConjClassesMulEquivCoinvariants :
    (σ : L →ₐ[k] L).TwistedConjClasses H ≃*
      Multiplicative (cocharacterAut H σ).zpowersRepresentation.Coinvariants where
  toEquiv := (twistedConjClassesEquivCoinvariants hsplit ho hsurj hlang).trans Multiplicative.ofAdd
  map_mul' x y := congrArg Multiplicative.ofAdd
    (twistedConjClassesEquivCoinvariants_mul hsplit ho hsurj hlang x y)

/-- The group isomorphism has the same values as the classification bijection. -/
@[simp]
theorem twistedConjClassesMulEquivCoinvariants_apply (x : (σ : L →ₐ[k] L).TwistedConjClasses H) :
    twistedConjClassesMulEquivCoinvariants hsplit ho hsurj hlang x =
      .ofAdd (twistedConjClassesEquivCoinvariants hsplit ho hsurj hlang x) :=
  (rfl)

/-- The inverse group isomorphism uses the inverse classification bijection. -/
@[simp]
theorem twistedConjClassesMulEquivCoinvariants_symm_apply
    (x : Multiplicative (cocharacterAut H σ).zpowersRepresentation.Coinvariants) :
    (twistedConjClassesMulEquivCoinvariants hsplit ho hsurj hlang).symm x =
      (twistedConjClassesEquivCoinvariants hsplit ho hsurj hlang).symm x.toAdd :=
  (rfl)

end IsCocomm

/-- The class of points that corresponds to the class of a cocharacter `λ` is the class of `λ(u)`,
for every `u` with `o u = 1`. -/
theorem twistedConjClassesEquivCoinvariants_symm_mk {u : Lˣ} (hu : o u = .ofAdd 1)
    (l : CocharacterGroup k L H) :
    (twistedConjClassesEquivCoinvariants hsplit ho hsurj hlang).symm
        (Coinvariants.mk (cocharacterAut H σ).zpowersRepresentation l) =
      .mk _ (pointOfCocharacter hsplit u (.ofAdd l)) := by
  rw [Equiv.symm_apply_eq, twistedConjClassesEquivCoinvariants_mk,
    cocharacterOfPoint_pointOfCocharacter hsplit hu, toAdd_ofAdd]

/-- **Naturality of the bijection.** For a morphism `φ : H →ₐc[k] H'` of coordinate rings, the
bijections for `Spec H'` and `Spec H` carry the map on classes induced by `φ` to the map on
coinvariants induced by the map on cocharacters. -/
theorem twistedConjClassesEquivCoinvariants_mapDomain {H' : Type*} [CommRing H'] [HopfAlgebra k H']
    [Module.IsTorsionFree L (L ⊗[k] H')] [Group.FG (CharacterGroup k L H')]
    [IsMulTorsionFree (CharacterGroup k L H')] (hsplit' : SplitsOver k L H') (φ : H →ₐc[k] H')
    (c : (σ : L →ₐ[k] L).TwistedConjClasses H') :
    twistedConjClassesEquivCoinvariants hsplit ho hsurj hlang
        (AlgHom.TwistedConjClasses.mapDomain (σ : L →ₐ[k] L) φ c) =
      cocharacterCoinvariantsMap φ σ
        (twistedConjClassesEquivCoinvariants hsplit' ho hsurj hlang c) := by
  obtain ⟨b, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ c
  rw [AlgHom.TwistedConjClasses.mapDomain_mk, twistedConjClassesEquivCoinvariants_mk,
    twistedConjClassesEquivCoinvariants_mk, toAdd_cocharacterOfPoint_mapDomain hsplit hsplit',
    cocharacterCoinvariantsMap_mk]

include ho hsurj hlang in
/-- Under the hypotheses of `twistedConjClassesEquivCoinvariants`, if `σ` acts on the characters by
inversion, two points are `σ`-conjugate exactly when their cocharacters agree modulo `2`. -/
theorem twistedConjClasses_mk_eq_mk_iff_of_smul_eq_inv
    (hinv : ∀ χ : CharacterGroup k L H, σ • χ = χ⁻¹) (b c : WithConv (H →ₐ[k] L)) :
    (.mk _ b : (σ : L →ₐ[k] L).TwistedConjClasses H) = .mk _ c ↔
      ∃ m, m + m + (cocharacterOfPoint hsplit o b).toAdd =
        (cocharacterOfPoint hsplit o c).toAdd := by
  rw [← (twistedConjClassesEquivCoinvariants hsplit ho hsurj hlang).injective.eq_iff,
    twistedConjClassesEquivCoinvariants_mk, twistedConjClassesEquivCoinvariants_mk,
    AddEquiv.zpowersRepresentation_mk_eq_mk_iff]
  refine exists_congr fun m ↦ ?_
  rw [cocharacterAut_eq_neg_of_smul_eq_inv hinv, AddEquiv.neg_apply, sub_neg_eq_add, add_right_comm]

end Classes

section Newton

variable [Group.FG (CharacterGroup k L H)] (ho : o.comp (Units.map (σ : L →* L)) = o)

/-- **The Newton cocharacter of a `σ`-conjugacy class** of a group which is diagonalizable over `L`:
the average over the powers of `σ` of the cocharacter `χ ↦ o (χ(b))` of a representative `b`. -/
noncomputable def newtonCocharacter :
    (σ : L →ₐ[k] L).TwistedConjClasses H →
      RationalCocharacterGroup k L H :=
  MonoidHom.TwistedConjClasses.lift
    (fun b ↦ cocharacterAverage σ (cocharacterOfPoint hsplit o b).toAdd) fun g b ↦ by
    rw [MonoidHom.toAdd_apply_mul_mul_inv_map (toAdd_cocharacterOfPoint_mapValue hsplit ho),
      add_comm (cocharacterOfPoint hsplit o b).toAdd]
    exact cocharacterAverage_add_sub (mem_periodicPts_cocharacterAut σ _) _

/-- The Newton cocharacter of the class of `b` is the average of the cocharacter of `b`. -/
@[simp]
theorem newtonCocharacter_mk (b : WithConv (H →ₐ[k] L)) :
    newtonCocharacter hsplit ho (.mk _ b) =
      cocharacterAverage σ (cocharacterOfPoint hsplit o b).toAdd := by
  rw [newtonCocharacter, MonoidHom.TwistedConjClasses.lift_mk]

/-- A twisted conjugacy class has zero Newton cocharacter precisely when its image in
the integral coinvariants is torsion. -/
theorem newtonCocharacter_eq_zero_iff_isOfFinAddOrder_toCoinvariants
    (x : (σ : L →ₐ[k] L).TwistedConjClasses H) :
    newtonCocharacter hsplit ho x = 0 ↔
      IsOfFinAddOrder (MonoidHom.TwistedConjClasses.toCoinvariants (cocharacterOfPoint hsplit o)
        (toAdd_cocharacterOfPoint_mapValue hsplit ho) x) := by
  obtain ⟨b, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ x
  rw [newtonCocharacter_mk, MonoidHom.TwistedConjClasses.toCoinvariants_mk,
    cocharacterAverage_eq_zero_iff_isOfFinAddOrder]

/-- The classification bijection identifies the zero Newton fibre with the torsion
subgroup of the integral coinvariants. -/
theorem newtonCocharacter_eq_zero_iff_isOfFinAddOrder
    [IsMulTorsionFree (CharacterGroup k L H)] (hsurj : Surjective o)
    (hlang : ∀ n ≠ 0, (o.ker : Set Lˣ) ⊆ Set.range (commutatorMap (Units.map (σ : L →* L))^[n]))
    (x : (σ : L →ₐ[k] L).TwistedConjClasses H) :
    newtonCocharacter hsplit ho x = 0 ↔
      IsOfFinAddOrder (twistedConjClassesEquivCoinvariants hsplit ho hsurj hlang x) :=
  newtonCocharacter_eq_zero_iff_isOfFinAddOrder_toCoinvariants hsplit ho x

/-- The Newton cocharacter of the class of points that corresponds to the class of a cocharacter `λ`
under `twistedConjClassesEquivCoinvariants` is the average of `λ` over the powers of `σ`. -/
@[simp]
theorem newtonCocharacter_twistedConjClassesEquivCoinvariants_symm_mk
    [IsMulTorsionFree (CharacterGroup k L H)] (hsurj : Surjective o)
    (hlang : ∀ n ≠ 0, (o.ker : Set Lˣ) ⊆ Set.range (commutatorMap (Units.map (σ : L →* L))^[n]))
    (l : CocharacterGroup k L H) :
    newtonCocharacter hsplit ho ((twistedConjClassesEquivCoinvariants hsplit ho hsurj hlang).symm
        (Coinvariants.mk (cocharacterAut H σ).zpowersRepresentation l)) =
      cocharacterAverage σ l := by
  obtain ⟨u, hu⟩ := hsurj (.ofAdd 1)
  rw [twistedConjClassesEquivCoinvariants_symm_mk hsplit ho hsurj hlang hu, newtonCocharacter_mk,
    cocharacterOfPoint_pointOfCocharacter hsplit hu, toAdd_ofAdd]

/-- **Newton cocharacters are invariant under `σ`.** -/
@[simp]
theorem rationalCocharacterRepresentation_newtonCocharacter
    (c : (σ : L →ₐ[k] L).TwistedConjClasses H) :
    rationalCocharacterRepresentation k L H σ (newtonCocharacter hsplit ho c) =
      newtonCocharacter hsplit ho c := by
  obtain ⟨b, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ c
  rw [newtonCocharacter_mk, rationalCocharacterRepresentation_cocharacterAverage]

/-- **Naturality of the Newton cocharacter.** For a morphism `φ : H →ₐc[k] H'` of coordinate rings,
the Newton cocharacter of the image of a class under the map induced by `φ` is the image of its
Newton cocharacter. -/
theorem newtonCocharacter_mapDomain {H' : Type*} [CommRing H'] [HopfAlgebra k H']
    [Module.IsTorsionFree L (L ⊗[k] H')] [Group.FG (CharacterGroup k L H')]
    (hsplit' : SplitsOver k L H') (φ : H →ₐc[k] H') (c : (σ : L →ₐ[k] L).TwistedConjClasses H') :
    newtonCocharacter hsplit ho (AlgHom.TwistedConjClasses.mapDomain (σ : L →ₐ[k] L) φ c) =
      (cocharacterMap L φ).rTensor ℚ (newtonCocharacter hsplit' ho c) := by
  obtain ⟨b, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ c
  rw [AlgHom.TwistedConjClasses.mapDomain_mk, newtonCocharacter_mk, newtonCocharacter_mk,
    toAdd_cocharacterOfPoint_mapDomain hsplit hsplit',
    rTensor_cocharacterMap_cocharacterAverage φ (mem_periodicPts_cocharacterAut σ _)]

/-- If `σ` acts on the characters by inversion, all Newton cocharacters vanish. -/
theorem newtonCocharacter_eq_zero_of_smul_eq_inv (hinv : ∀ χ : CharacterGroup k L H, σ • χ = χ⁻¹)
    (c : (σ : L →ₐ[k] L).TwistedConjClasses H) : newtonCocharacter hsplit ho c = 0 := by
  obtain ⟨b, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ c
  rw [newtonCocharacter_mk, cocharacterAverage_eq_zero_of_smul_eq_inv hinv]

end Newton

end TauCeti.MultiplicativeType
