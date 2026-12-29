/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Twisted.Diagonalizable
public import TauCeti.Algebra.MonoidAlgebra.CharacterTwist
import TauCeti.Algebra.MonoidAlgebra.MapDomain

/-!
# Restriction of twisted class functions to a diagonalizable subgroup

Let `G = Spec H` be an affine group over a commutative ring `R`, let `σ` be an endomorphism of `G`,
and let `D(X) → G` be a homomorphism from a diagonalizable group, given by `π : H →ₐc[R] R[X]`.
Suppose that `σ` acts on `D(X)` through an endomorphism `f` of the character group `X`. A twisted
class function of `G` for `σ` restricts to a twisted class function of `D(X)` for `f`, that is to an
element of the group algebra `R[X ^ f]` of the characters fixed by `f`.

The restriction has a further symmetry. Suppose that a rational point `n` of `G` acts on `D(X)`
through `w : X → X` and that `n σ(n)⁻¹` is the point of `D(X)` with character `c`. Then the
restriction `q` satisfies `q(w(t) c) = q(t)`, so its coefficients satisfy `q_{w x} = c(x) q_x`. If
`σ(n) = n`, then `c = 1`. For a closed subgroup `D(X)` the automorphisms `w` that come from such `n`
form a subgroup `twistedWeylGroup σ π hπ` of the Weyl group. It commutes with `f`, so it acts on
`X ^ f`, and restriction is an algebra map from the twisted class functions to the invariants
`R[X ^ f] ^ W_σ`.

For a split maximal torus of a connected reductive group over an algebraically closed field and an
automorphism `σ` that preserves a pinning, this map is an isomorphism. That theorem is not proved
here. The file only contains a criterion for injectivity: it is enough that the coordinate map of
`(t, g) ↦ g⁻¹ t σ(g)`, from `D(X) × G` to `G`, is injective.

## Main definitions

* `BialgHom.twistedClassFunctionsRestrictFixed`: restriction as a map to `R[X ^ f]`.
* `BialgHom.twistedWeylGroup`: the automorphisms of `X` induced by the points of the normalizer that
  are fixed by `σ`.
* `BialgHom.twistedWeylInvariants`: the invariants of this group in `R[X ^ f]`.
* `BialgHom.twistedClassFunctionsRestrict`: restriction as a map to the invariants.

## Main results

* `BialgHom.ConjugatesBy.coeff_apply_of_mem_twistedClassFunctions`: the relation between the
  coefficients at `x` and `w x`.
* `BialgHom.apply_comm_of_mem_twistedWeylGroup`: the twisted Weyl group commutes with `f`.
* `BialgHom.twistedWeylGroup_id`: for `σ = 1` this is the Weyl group.
* `BialgHom.twistedClassFunctionsRestrict_injective`: the criterion for injectivity.

## References

* D. Treumann, A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*, Annals of
  Mathematics 183 (2016), §7.3.
* R. Steinberg, *Regular elements of semisimple algebraic groups*, Publ. Math. IHÉS 25 (1965), §6,
  for the case `σ = 1`.
-/

public section

open TauCeti TauCeti.DiagonalizableGroup TauCeti.HopfAlgebra WithConv
open scoped TensorProduct

namespace BialgHom

noncomputable section

variable {R H X : Type*} [CommGroup X] {f : X →* X}

section Fixed

variable [CommSemiring R] [CommSemiring H] [HopfAlgebra R H] {σ : H →ₐc[R] H}
variable (π : H →ₐc[R] MonoidAlgebra R X)
  (hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom R f).comp π)

/-- **Restriction of twisted class functions to a diagonalizable group.** If `σ` acts on `D(X)`
through `f`, then the restriction of a twisted class function to `D(X)` is a combination of the
characters fixed by `f`. This is the resulting algebra map to `R[X ^ f]`. -/
def twistedClassFunctionsRestrictFixed :
    twistedClassFunctions σ →ₐ[R] MonoidAlgebra R (fixedSubgroup f) :=
  (fixedCharactersEquiv R f).symm.toAlgHom.comp (twistedClassFunctionsMap π hσ)

/-- The restriction to `D(X)` has the same coefficients as `π p`. -/
@[simp]
theorem coeff_twistedClassFunctionsRestrictFixed (p : twistedClassFunctions σ)
    (x : fixedSubgroup f) :
    (twistedClassFunctionsRestrictFixed π hσ p).coeff x = (π p).coeff x := by
  simp [twistedClassFunctionsRestrictFixed]

/-- The restriction to `D(X)`, as a function on `D(X)`, is `π p`. -/
@[simp]
theorem mapDomain_twistedClassFunctionsRestrictFixed (p : twistedClassFunctions σ) :
    MonoidAlgebra.mapDomain Subtype.val (twistedClassFunctionsRestrictFixed π hσ p) =
      π p := by
  rw [← coe_fixedCharactersEquiv, twistedClassFunctionsRestrictFixed, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply, coe_twistedClassFunctionsMap]

/-- The value of the restriction at the restriction to `X ^ f` of a character `χ` is the value of
the twisted class function at the point of `D(X)` with character `χ`. -/
theorem point_twistedClassFunctionsRestrictFixed {A : Type*} [CommSemiring A] [Algebra R A]
    (χ : X →* Aˣ) (p : twistedClassFunctions σ) :
    point (χ.comp (fixedSubgroup f).subtype) (twistedClassFunctionsRestrictFixed π hσ p) =
      (π.mapDomain (toConv (point χ))).ofConv p := by
  have h : point (R := R) (χ.comp (fixedSubgroup f).subtype) =
      (point χ).comp (MonoidAlgebra.mapDomainAlgHom R R (fixedSubgroup f).subtype) :=
    MonoidAlgebra.algHom_ext (fun x ↦ by simp) (by ext)
  rw [mapDomain_apply_apply, ← mapDomain_twistedClassFunctionsRestrictFixed π hσ p, h,
    AlgHom.comp_apply, MonoidAlgebra.mapDomainAlgHom_apply, Subgroup.coe_subtype, ofConv_toConv]

/-- **A criterion for injectivity.** A twisted class function is determined by its restriction to
`D(X)` if the coordinate map of `(t, g) ↦ g⁻¹ t σ(g)`, from `D(X) × G` to `G`, is injective. -/
theorem twistedClassFunctionsRestrictFixed_injective
    (h : Function.Injective ((Algebra.TensorProduct.map (π : H →ₐ[R] MonoidAlgebra R X)
      (AlgHom.id R H)).comp (twoSidedTranslationCoactAlgHom (.id R H) σ))) :
    Function.Injective (twistedClassFunctionsRestrictFixed π hσ) := by
  intro p q hpq
  have hπ : π p = π q := by
    rw [← mapDomain_twistedClassFunctionsRestrictFixed π hσ p, hpq,
      mapDomain_twistedClassFunctionsRestrictFixed]
  refine Subtype.ext (h ?_)
  rw [AlgHom.comp_apply, AlgHom.comp_apply, mem_twistedClassFunctions_iff.mp p.property,
    mem_twistedClassFunctions_iff.mp q.property]
  simp [hπ]

variable {π}

/-- Suppose that a rational point `n` acts on `D(X)` through `w`, and that `n σ(n)⁻¹` is the point
of `D(X)` with character `c`. Then the restriction `q` of a twisted class function satisfies `q(w(t)
c) = q(t)`. -/
theorem ConjugatesBy.mapDomain_charTwist_of_mem_twistedClassFunctions {n : WithConv (H →ₐ[R] R)}
    {w : X →* X} (h : π.ConjugatesBy n w) {c : X →* Rˣ}
    (hn : n * (σ.mapDomain n)⁻¹ = π.mapDomain (toConv (point c))) {p : H}
    (hp : p ∈ twistedClassFunctions σ) :
    MonoidAlgebra.mapDomain w (MonoidAlgebra.charTwist c (π p)) = π p := by
  let ι := Algebra.ofId R (MonoidAlgebra R X)
  let t := toConv (AlgHom.id R (MonoidAlgebra R X))
  -- The function `q(w(t) c)` for the universal point `t`.
  have hw : (pointsMap w t * AlgHom.mapValue ι (toConv (point c))).ofConv =
      (MonoidAlgebra.mapDomainAlgHom R R w).comp (MonoidAlgebra.charTwist c).toAlgHom := by
    refine MonoidAlgebra.algHom_ext (fun x ↦ ?_) (by ext)
    rw [MonoidAlgebra.convMul_algHom_single_one]
    simp [ι, t, Algebra.ofId_apply, MonoidAlgebra.single_mul_single]
  have hq := apply_mul_mul_inv_of_mem_twistedClassFunctions hp (AlgHom.mapValue ι n)
    (π.mapDomain t)
  rw [h.mapValue_mul_mapDomain, mapDomain_mapValue_apply, mul_assoc, ← map_inv, ← map_mul, hn,
    ← mapDomain_mapValue_apply, ← map_mul, mapDomain_apply_apply, mapDomain_apply_apply, hw] at hq
  simpa [t] using hq

/-- **The symmetry of the restriction of a twisted class function.** Suppose that a rational point
`n` acts on `D(X)` through an injective `w`, and that `n σ(n)⁻¹` is the point of `D(X)` with
character `c`. Then the coefficient at `w x` is `c x` times the coefficient at `x`. -/
theorem ConjugatesBy.coeff_apply_of_mem_twistedClassFunctions {n : WithConv (H →ₐ[R] R)}
    {w : X →* X} (h : π.ConjugatesBy n w) (hw : Function.Injective w) {c : X →* Rˣ}
    (hn : n * (σ.mapDomain n)⁻¹ = π.mapDomain (toConv (point c))) {p : H}
    (hp : p ∈ twistedClassFunctions σ) (x : X) :
    (π p).coeff (w x) = c x * (π p).coeff x := by
  conv_lhs => rw [← h.mapDomain_charTwist_of_mem_twistedClassFunctions hn hp]
  rw [MonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain_apply_of_injective hw,
    MonoidAlgebra.coeff_charTwist]

include hσ in
/-- If `n` and `σ(n)` act on a closed subgroup `D(X)` through the same endomorphism `w` of `X`, then
`w` commutes with the endomorphism `f` through which `σ` acts. -/
theorem ConjugatesBy.comp_comm_of_mapDomain [Nontrivial R] (hπ : Function.Surjective π)
    {n : WithConv (H →ₐ[R] R)} {w : X →* X} (h : π.ConjugatesBy n w)
    (h' : π.ConjugatesBy (σ.mapDomain n) w) : w.comp f = f.comp w := by
  -- On the points of `D(X)` the endomorphism `σ` is `pointsMap f`.
  have hf (s : WithConv (MonoidAlgebra R X →ₐ[R] MonoidAlgebra R X)) :
      σ.mapDomain (π.mapDomain s) = π.mapDomain (pointsMap f s) := by
    rw [← MonoidHom.comp_apply, ← mapDomain_comp, hσ, mapDomain_comp, MonoidHom.comp_apply,
      pointsMap]
  -- Apply `σ` to `n t = w(t) n` for the universal point `t`, and compare with `σ(n) σ(t)`.
  have h₁ := congrArg σ.mapDomain (conjugatesBy_iff_groupLikePoint.mp h)
  rw [map_mul, map_mul, hf, hf, mapDomain_mapValue_apply, h'.mapValue_mul_mapDomain] at h₁
  have h₂ := mapDomain_injective_of_surjective π hπ (mul_right_cancel h₁)
  rw [pointsMap_groupLikePoint, pointsMap_groupLikePoint, pointsMap_groupLikePoint,
    MonoidHom.id_comp] at h₂
  exact (groupLikePoint_injective R R h₂).symm

end Fixed

section Weyl

variable [CommRing R] [CommRing H] [HopfAlgebra R H] [ConnectedSpace (PrimeSpectrum R)]
variable (σ : H →ₐc[R] H) (π : H →ₐc[R] MonoidAlgebra R X) (hπ : Function.Surjective π)

/-- The **twisted Weyl group** of a closed diagonalizable subgroup `D(X)` of `G` for an endomorphism
`σ` of `G`: the automorphisms of `X` induced by the rational points of the normalizer of `D(X)` that
are fixed by `σ`. For the maximal torus of a pinned split reductive group over a field and an
automorphism `σ` that preserves the pinning, this is the subgroup of the Weyl group fixed by `σ`.
The analogue for root data is `RootPairing.fixedWeylGroup`. -/
def twistedWeylGroup : Subgroup (MulAut X) :=
  ((fixedSubgroup σ.mapDomain).subgroupOf (normalizerPoints π hπ)).map
    (normalizerCharacterHom π hπ)

variable {σ π hπ}

/-- An automorphism of `X` is in the twisted Weyl group exactly when some rational point fixed by
`σ` acts on `D(X)` through it. -/
theorem mem_twistedWeylGroup_iff_exists_conjugatesBy {w : MulAut X} :
    w ∈ twistedWeylGroup σ π hπ ↔
      ∃ n : WithConv (H →ₐ[R] R), σ.mapDomain n = n ∧ π.ConjugatesBy n w.toMonoidHom := by
  rw [twistedWeylGroup, Subgroup.mem_map]
  constructor
  · rintro ⟨n, hn, rfl⟩
    refine ⟨(n⁻¹ : normalizerPoints π hπ), ?_, ?_⟩
    · rw [Subgroup.coe_inv, map_inv, mem_fixedSubgroup.mp (Subgroup.mem_subgroupOf.mp hn)]
    · simpa only [inv_inv] using conjugatesBy_normalizerCharacterHom hπ n⁻¹
  · rintro ⟨n, hn, h⟩
    have h' : π.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom n⁻¹⁻¹) =
        (MonoidAlgebra.domCongr R R w).toAlgHom.comp π.toAlgHom := by
      rw [inv_inv]
      exact conjugatesBy_toMonoidHom_iff_comp_pointConjugationAlgHom.mp h
    refine ⟨_, ?_, normalizerCharacterHom_of_comp_eq π hπ n⁻¹ w h'⟩
    rw [Subgroup.mem_subgroupOf, mem_fixedSubgroup, map_inv, hn]

variable (σ π hπ) in
/-- The twisted Weyl group is a subgroup of the Weyl group. -/
theorem twistedWeylGroup_le_weylGroup : twistedWeylGroup σ π hπ ≤ weylGroup π hπ := fun _ hw ↦ by
  obtain ⟨n, -, h⟩ := mem_twistedWeylGroup_iff_exists_conjugatesBy.mp hw
  exact (mem_weylGroup_iff_exists_conjugatesBy π hπ).mpr ⟨n, h⟩

variable (π hπ) in
/-- For the identity endomorphism the twisted Weyl group is the Weyl group. -/
@[simp]
theorem twistedWeylGroup_id : twistedWeylGroup (.id R H) π hπ = weylGroup π hπ :=
  Subgroup.ext fun w ↦ by
    simp [mem_twistedWeylGroup_iff_exists_conjugatesBy, mem_weylGroup_iff_exists_conjugatesBy]

/-- If `σ` acts on `D(X)` through `f`, then the twisted Weyl group commutes with `f`. -/
theorem apply_comm_of_mem_twistedWeylGroup
    (hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom R f).comp π) {w : MulAut X}
    (hw : w ∈ twistedWeylGroup σ π hπ) : (w : X →* X).comp f = f.comp (w : X →* X) := by
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  obtain ⟨n, hn, h⟩ := mem_twistedWeylGroup_iff_exists_conjugatesBy.mp hw
  exact h.comp_comm_of_mapDomain hσ hπ (hn.symm ▸ h)

variable (σ π hπ f) in
/-- The **twisted Weyl invariants**: the elements of `R[X ^ f]` that are fixed by the twisted Weyl
group as functions on `D(X)`. If `σ` acts on `D(X)` through `f`, then the twisted Weyl group acts on
`X ^ f` and these are the invariants of the action
(`BialgHom.mem_twistedWeylInvariants_iff_domCongr`). -/
def twistedWeylInvariants : Subalgebra R (MonoidAlgebra R (fixedSubgroup f)) :=
  ⨅ w : twistedWeylGroup σ π hπ, AlgHom.equalizer
    ((MonoidAlgebra.domCongr R R (w : MulAut X)).toAlgHom.comp
      (MonoidAlgebra.mapDomainAlgHom R R (fixedSubgroup f).subtype))
    (MonoidAlgebra.mapDomainAlgHom R R (fixedSubgroup f).subtype)

/-- An element of `R[X ^ f]` is a twisted Weyl invariant exactly when the twisted Weyl group fixes
it as a function on `D(X)`. -/
@[simp]
theorem mem_twistedWeylInvariants_iff {q : MonoidAlgebra R (fixedSubgroup f)} :
    q ∈ twistedWeylInvariants f σ π hπ ↔ ∀ w ∈ twistedWeylGroup σ π hπ,
      MonoidAlgebra.domCongr R R w (MonoidAlgebra.mapDomain Subtype.val q) =
        MonoidAlgebra.mapDomain Subtype.val q := by
  simp [twistedWeylInvariants, Algebra.mem_iInf, AlgHom.mem_equalizer]

/-- If `σ` acts on `D(X)` through `f`, then an element of `R[X ^ f]` is a twisted Weyl invariant
exactly when it is fixed by the action of the twisted Weyl group on `X ^ f`. -/
theorem mem_twistedWeylInvariants_iff_domCongr
    (hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom R f).comp π)
    {q : MonoidAlgebra R (fixedSubgroup f)} :
    q ∈ twistedWeylInvariants f σ π hπ ↔ ∀ (w : MulAut X) (hw : w ∈ twistedWeylGroup σ π hπ),
      MonoidAlgebra.domCongr R R
        (fixedSubgroupCongr w (apply_comm_of_mem_twistedWeylGroup hσ hw)) q = q := by
  rw [mem_twistedWeylInvariants_iff]
  refine forall₂_congr fun w hw ↦ ?_
  rw [← (MonoidAlgebra.mapDomain_injective (R := R) Subtype.val_injective).eq_iff]
  simp only [MonoidAlgebra.domCongr_eq_mapDomainRingHom, MonoidAlgebra.mapDomainRingHom_apply,
    MonoidAlgebra.mapDomain_mapDomain]
  exact Eq.congr_left (congrArg (MonoidAlgebra.mapDomain · q)
    (funext fun x ↦ (coe_fixedSubgroupCongr_apply w _ x).symm))

variable (hπ) in
/-- **Twisted class functions restrict to twisted Weyl invariants.** -/
theorem twistedClassFunctionsRestrictFixed_mem_twistedWeylInvariants
    (hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom R f).comp π) (p : twistedClassFunctions σ) :
    twistedClassFunctionsRestrictFixed π hσ p ∈ twistedWeylInvariants f σ π hπ := by
  refine mem_twistedWeylInvariants_iff.mpr fun w hw ↦ ?_
  obtain ⟨n, hn, h⟩ := mem_twistedWeylGroup_iff_exists_conjugatesBy.mp hw
  have hc : n * (σ.mapDomain n)⁻¹ = π.mapDomain (toConv (point (1 : X →* Rˣ))) := by
    rw [hn, mul_inv_cancel, ← pointsMulEquiv_symm_apply, map_one, map_one]
  rw [mapDomain_twistedClassFunctionsRestrictFixed, MonoidAlgebra.domCongr_eq_mapDomainRingHom,
    MonoidAlgebra.mapDomainRingHom_apply]
  simpa using h.mapDomain_charTwist_of_mem_twistedClassFunctions hc p.property

variable (π hπ) in
/-- **The twisted Chevalley restriction map**: restriction of twisted class functions to a closed
diagonalizable subgroup `D(X)`, as an algebra map to the twisted Weyl invariants in `R[X ^ f]`. -/
def twistedClassFunctionsRestrict
    (hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom R f).comp π) :
    twistedClassFunctions σ →ₐ[R] twistedWeylInvariants f σ π hπ :=
  (twistedClassFunctionsRestrictFixed π hσ).codRestrict _
    (twistedClassFunctionsRestrictFixed_mem_twistedWeylInvariants hπ hσ)

@[simp]
theorem coe_twistedClassFunctionsRestrict
    (hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom R f).comp π) (p : twistedClassFunctions σ) :
    (twistedClassFunctionsRestrict π hπ hσ p : MonoidAlgebra R (fixedSubgroup f)) =
      twistedClassFunctionsRestrictFixed π hσ p :=
  (rfl)

/-- **A criterion for injectivity.** The twisted Chevalley restriction map is injective if the
coordinate map of `(t, g) ↦ g⁻¹ t σ(g)`, from `D(X) × G` to `G`, is injective. -/
theorem twistedClassFunctionsRestrict_injective
    (hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom R f).comp π)
    (h : Function.Injective ((Algebra.TensorProduct.map (π : H →ₐ[R] MonoidAlgebra R X)
      (AlgHom.id R H)).comp (twoSidedTranslationCoactAlgHom (.id R H) σ))) :
    Function.Injective (twistedClassFunctionsRestrict π hπ hσ) := fun _ _ hpq ↦
  twistedClassFunctionsRestrictFixed_injective π hσ h (congrArg Subtype.val hpq)

end Weyl

end

end BialgHom
