/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Quotient
public import TauCeti.NumberTheory.LocalField.RamificationGroup
public import TauCeti.NumberTheory.LocalField.Unramified.Maximal
public import TauCeti.NumberTheory.LocalField.Unramified.ZHat

import TauCeti.Algebra.CharP.Lemmas
import TauCeti.Algebra.CharP.LocalRing
import TauCeti.Algebra.GroupWithZero.Basic
import TauCeti.GroupTheory.OrderOfElement.Basic
import TauCeti.NumberTheory.LocalField.InertiaDegree
import TauCeti.NumberTheory.LocalField.Teichmuller
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.ZMod
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# The inertia subgroup of the absolute Galois group of a local field

Let `K` be a nonarchimedean local field with residue field of cardinality `q`, let `K^{alg}` be
its algebraic closure, and let `G_K = Field.absoluteGaloisGroup K = Gal(K^{alg}/K)`. This file
defines the **inertia subgroup**

`TauCeti.inertiaSubgroup K ≤ G_K`,

the automorphisms of `K^{alg}` fixing the maximal unramified extension `K^{ur}` of `K` inside
`K^{alg}`, so that `IntermediateField.fixingSubgroupEquiv` identifies it with `Gal(K^{alg}/K^{ur})`.
It is a closed normal subgroup, and it sits in the exact sequence

`1 → I_K → G_K → Gal(K^{ur}/K) → 1`

given by restriction `TauCeti.restrictMaximalUnramifiedHom K`, which is surjective with kernel
`I_K`; the unramified quotient `G_K ⧸ I_K` is identified with `Gal(K^{ur}/K)` as a topological
group. Inertia is not open in `G_K`, since `Gal(K^{ur}/K) ≃ ℤ̂` is infinite. A finite separable
subextension of `K^{alg}/K` is unramified exactly when inertia fixes it, and on a finite normal
subextension `L` inertia restricts into the inertia group `G_0` of `L/K`.

An **arithmetic Frobenius lift** is an element of `G_K` restricting to the arithmetic Frobenius
`TauCeti.maximalUnramifiedFrobenius` of `K^{ur}/K`; equivalently, it raises every root of every
polynomial `X^{q^f} − X`, `f ≠ 0`, to the `q`-th power. Lifts exist, they form a single left coset
of `I_K`, and each of them generates `G_K` topologically together with `I_K`.

## Main definitions

* `TauCeti.inertiaSubgroup K`: the inertia subgroup `I_K` of `G_K`.
* `TauCeti.restrictMaximalUnramifiedHom K`: restriction `G_K →* Gal(K^{ur}/K)`.
* `TauCeti.unramifiedQuotient K`, `TauCeti.unramifiedDegree K`: the quotient `G_K ⧸ I_K` and its
  canonical quotient map.
* `TauCeti.quotientInertiaSubgroupEquiv K`: the unramified quotient `G_K ⧸ I_K ≃ₜ* Gal(K^{ur}/K)`.
* `TauCeti.IsArithFrobeniusLift K σ`: `σ ∈ G_K` restricts to the arithmetic Frobenius of `K^{ur}`.
* `TauCeti.arithFrobLift K`: a chosen arithmetic Frobenius lift.
* `TauCeti.unramifiedQuotientEquivZHat K`, `TauCeti.unramifiedZHatHom K`: the identification
  `G_K ⧸ I_K ≃ₜ* ℤ̂` through `Gal(K^{ur}/K)`, and the projection `G_K →ₜ* ℤ̂`.

## Main results

* `TauCeti.mem_inertiaSubgroup_iff_pow_natCard_pow_eq_self`: `σ ∈ I_K` exactly when `σ` fixes the
  roots of the polynomials `X^{q^f} − X`.
* `TauCeti.apply_eq_self_of_mem_inertiaSubgroup_of_pow_eq_one`,
  `TauCeti.mem_inertiaSubgroup_iff_forall_pow_eq_one`: `I_K` is the subgroup fixing the roots of
  unity of order prime to the residue characteristic.
* `TauCeti.exists_mem_inertiaSubgroup_apply_eq_of_pow_eq_uniformizer`: `I_K` is transitive on the
  `m`-th roots of a uniformizer, for every `m`, and
  `TauCeti.exists_mem_inertiaSubgroup_apply_eq_and_apply_eq_of_pow_eq_uniformizer`: it is transitive
  on pairs of an `a`-th root and a `b`-th root, for coprime `a` and `b`.
* `TauCeti.isClosed_inertiaSubgroup`, `TauCeti.inertiaSubgroup_normal`: `I_K` is closed and normal.
* `TauCeti.maximalUnramifiedExtension_eq_fixedField_inf_separableClosure`: conversely, `K^{ur}` is
  the separable part of the field fixed by `I_K`.
* `TauCeti.not_isOpen_inertiaSubgroup`: `I_K` is not open in `G_K`.
* `TauCeti.restrictMaximalUnramifiedHom_surjective`, `TauCeti.ker_restrictMaximalUnramifiedHom`:
  restriction `G_K → Gal(K^{ur}/K)` is surjective with kernel `I_K`.
* `TauCeti.unramifiedDegree_surjective`, `TauCeti.continuous_unramifiedDegree`,
  `TauCeti.ker_unramifiedDegree`: the quotient map `G_K → G_K ⧸ I_K` is a continuous surjection
  with kernel `I_K`.
* `TauCeti.inertiaSubgroup_le_fixingSubgroup_iff`: a finite separable subextension is unramified
  exactly when `I_K` fixes it.
* `TauCeti.restrictNormal_mem_lowerRamificationGroup_zero`: the restriction of an element of `I_K`
  to a finite normal subextension `L` lies in the inertia group `G_0` of `L/K`.
* `TauCeti.isArithFrobeniusLift_iff`, `TauCeti.exists_isArithFrobeniusLift`,
  `TauCeti.IsArithFrobeniusLift.setOf_eq_leftCoset`: the arithmetic Frobenius lifts are
  characterised by their action on the roots of the polynomials `X^{q^f} − X`, exist, and form a
  left coset of `I_K`.
* `TauCeti.restrictMaximalUnramifiedHom_eq_frobenius_pow_iff`: more generally, `σ` acts on
  `K^{ur}` as the `n`-th power of Frobenius exactly when it raises the roots of the polynomials
  `X^{q^f} − X` to the `q^n`-th power.
* `TauCeti.IsArithFrobeniusLift.apply_of_pow_eq_one`: a Frobenius lift acts on the roots of unity
  of order prime to the residue characteristic by `ζ ↦ ζ ^ q`.
* `TauCeti.IsArithFrobeniusLift.restrictNormalHom_unramifiedExtension_eq_frobeniusAlgEquiv`,
  `TauCeti.IsArithFrobeniusLift.zpowers_restrictNormalHom_unramifiedExtension`: a Frobenius lift
  restricts to the arithmetic Frobenius of the unramified extension of each degree `f`, which it
  therefore generates.
* `TauCeti.IsArithFrobeniusLift.zpow_mem_fixingSubgroup_unramifiedExtension_iff`: a Frobenius lift
  has order `d` on the unramified extension of degree `d`.
* `TauCeti.IsArithFrobeniusLift.smul_residueField_eq_pow`,
  `TauCeti.IsArithFrobeniusLift.restrictNormal_smul_residueField_eq_pow`: on a finite extension `L`
  embedded in `K^{alg}`, a Frobenius lift that preserves `L` acts on the residue field of `L` by
  `x ↦ x ^ q`.
* `TauCeti.IsArithFrobeniusLift.topologicalClosure_zpowers_sup_inertiaSubgroup`: a Frobenius lift
  and `I_K` generate `G_K` topologically.
* `TauCeti.IsArithFrobeniusLift.smul_eq_self_of_forall_mem_inertiaSubgroup`: a point with closed
  stabilizer fixed by inertia and by one arithmetic Frobenius lift is fixed by `G_K`.
  `TauCeti.IsArithFrobeniusLift.apply_eq_self_of_forall_mem_inertiaSubgroup` is the same for a
  linear action.
* `TauCeti.unramifiedZHatHom_surjective`, `TauCeti.ker_unramifiedZHatHom`,
  `TauCeti.unramifiedZHatHom_eq_gen_iff`: the projection `G_K → ℤ̂` is surjective with kernel
  `I_K`, and sends `σ` to `zHat.gen` exactly when `σ` is an arithmetic Frobenius lift.
* `TauCeti.unramifiedDegree_eq_symm_gen_inv_iff`: the class of `Φ` in `G_K ⧸ I_K ≃ ℤ̂` is
  `zHat.gen⁻¹` exactly when `Φ⁻¹` is an arithmetic Frobenius lift.
* `TauCeti.exists_eq_comp_unramifiedZHatHom`: a continuous homomorphism on `G_K` trivial on `I_K`
  factors through `G_K → ℤ̂`.

## References

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter III, §5.
* J. Neukirch, *Algebraic Number Theory*, Chapter II, §9.
-/

public section

noncomputable section

open ValuativeRel IntermediateField Pointwise

namespace TauCeti

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-! ### The inertia subgroup -/

/-- **The inertia subgroup** `I_K` of the absolute Galois group of a nonarchimedean local field `K`:
the automorphisms of the algebraic closure fixing the maximal unramified extension `K^{ur}`. Through
`IntermediateField.fixingSubgroupEquiv` it is `Gal(K^{alg}/K^{ur})`. -/
def inertiaSubgroup : Subgroup (Field.absoluteGaloisGroup K) :=
  (maximalUnramifiedExtension K (AlgebraicClosure K)).fixingSubgroup

/-- The inertia subgroup is the fixing subgroup of the maximal unramified extension. -/
theorem inertiaSubgroup_def :
    inertiaSubgroup K = (maximalUnramifiedExtension K (AlgebraicClosure K)).fixingSubgroup :=
  -- `(rfl)`, not `rfl`: keep the body opaque while exporting this equation across modules.
  (rfl)

variable {K} in
/-- An automorphism lies in the inertia subgroup exactly when it fixes every element of the
maximal unramified extension. -/
@[simp]
theorem mem_inertiaSubgroup_iff {σ : Field.absoluteGaloisGroup K} :
    σ ∈ inertiaSubgroup K ↔
      ∀ x ∈ maximalUnramifiedExtension K (AlgebraicClosure K),
        DFunLike.coe (F := Gal(AlgebraicClosure K/K)) σ x = x :=
  mem_fixingSubgroup_iff _ _

variable {K} in
/-- **Inertia, through the roots of `X^{q^f} − X`.** An automorphism of `K^{alg}` lies in the
inertia subgroup exactly when it fixes every root of every polynomial `X^{q^f} − X` with `f ≠ 0`,
where `q` is the cardinality of the residue field of `K`. -/
theorem mem_inertiaSubgroup_iff_pow_natCard_pow_eq_self {σ : Field.absoluteGaloisGroup K} :
    σ ∈ inertiaSubgroup K ↔
      ∀ (x : AlgebraicClosure K) (f : ℕ), f ≠ 0 → x ^ Nat.card 𝓀[K] ^ f = x →
        DFunLike.coe (F := Gal(AlgebraicClosure K/K)) σ x = x := by
  rw [mem_inertiaSubgroup_iff, maximalUnramifiedExtension_eq_adjoin]
  refine ⟨fun h x f hf hx ↦ h x (subset_adjoin _ _ ⟨f, hf, hx⟩), fun h x hx ↦ ?_⟩
  -- The field fixed by `σ` contains the generators of `K^{ur}`, hence `K^{ur}` itself.
  have hle : adjoin K {y : AlgebraicClosure K | ∃ f ≠ 0, y ^ Nat.card 𝓀[K] ^ f = y} ≤
      fixedField (Subgroup.zpowers (σ : Gal(AlgebraicClosure K/K))) :=
    adjoin_le_iff.2 fun y ⟨f, hf, hy⟩ ↦ (mem_fixedField_zpowers_iff _ y).2 (h y f hf hy)
  exact (mem_fixedField_zpowers_iff _ x).1 (hle hx)

variable {K} in
/-- **Inertia fixes the roots of unity of order prime to `p`.** If `m` is prime to the residue
characteristic of `K`, every `m`-th root of unity of `K^{alg}` lies in the maximal unramified
extension by `TauCeti.mem_maximalUnramifiedExtension_of_pow_eq_one`, and is therefore fixed by the
inertia subgroup. -/
theorem apply_eq_self_of_mem_inertiaSubgroup_of_pow_eq_one {σ : Gal(AlgebraicClosure K/K)}
    (hσ : σ ∈ inertiaSubgroup K) {m : ℕ} (hm : m.Coprime (ringChar 𝓀[K]))
    {ζ : AlgebraicClosure K} (hζ : ζ ^ m = 1) : σ ζ = ζ :=
  mem_inertiaSubgroup_iff.1 hσ ζ <| mem_maximalUnramifiedExtension_of_pow_eq_one
    ((CharP.prime_ringChar 𝓀[K]).coprime_iff_not_dvd.1 hm.symm) hζ

variable {K} in
/-- **Inertia is the fixer of the roots of unity of order prime to `p`.** An automorphism of
`K^{alg}` lies in the inertia subgroup exactly when it fixes every `m`-th root of unity for every
`m` prime to the residue characteristic `p` of `K`. Indeed `K^{ur}` is generated by the roots of
the polynomials `X^{q^f} − X`, and the nonzero ones are `(q^f − 1)`-th roots of unity. -/
theorem mem_inertiaSubgroup_iff_forall_pow_eq_one {σ : Gal(AlgebraicClosure K/K)} :
    σ ∈ inertiaSubgroup K ↔
      ∀ m : ℕ, m.Coprime (ringChar 𝓀[K]) → ∀ ζ : AlgebraicClosure K, ζ ^ m = 1 → σ ζ = ζ := by
  refine ⟨fun hσ m hm ζ hζ ↦ apply_eq_self_of_mem_inertiaSubgroup_of_pow_eq_one hσ hm hζ,
    fun h ↦ mem_inertiaSubgroup_iff_pow_natCard_pow_eq_self.2 fun x f hf hx ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · exact map_zero _
  -- `q ^ f − 1` is prime to `p`, since it is a unit in `𝒪[K]`.
  have hcop : (Nat.card 𝓀[K] ^ f - 1).Coprime (ringChar 𝓀[K]) :=
    ((CharP.prime_ringChar 𝓀[K]).coprime_iff_not_dvd.2 <|
      IsLocalRing.isUnit_natCast_iff_not_dvd.1 (isUnit_natCast_natCard_pow_sub_one K hf)).symm
  exact h _ hcop x (pow_sub_one_eq_one_of_pow_eq_self hx0 hx)

variable {K} in
/-- **Inertia is transitive on the `m`-th roots of a uniformizer** `π`, for every `m`. -/
theorem exists_mem_inertiaSubgroup_apply_eq_of_pow_eq_uniformizer {π : Kˣ}
    (hπ : IsUniformizer K π) {m : ℕ} {x y : AlgebraicClosure K}
    (hx : x ^ m = algebraMap K (AlgebraicClosure K) π)
    (hy : y ^ m = algebraMap K (AlgebraicClosure K) π) :
    ∃ σ : Gal(AlgebraicClosure K/K), σ ∈ inertiaSubgroup K ∧ σ x = y := by
  obtain ⟨g, hg⟩ :=
    exists_algEquiv_maximalUnramifiedExtension_apply_eq_of_pow_eq_uniformizer hπ hx hy
  exact ⟨g.restrictScalars K, mem_inertiaSubgroup_iff.2 fun z hz ↦ g.commutes ⟨z, hz⟩, hg⟩

variable {K} in
/-- **Inertia is transitive on pairs of roots of a uniformizer of coprime orders**: for coprime `a`
and `b`, it moves an `a`-th root and a `b`-th root of `π` simultaneously to prescribed ones. -/
theorem exists_mem_inertiaSubgroup_apply_eq_and_apply_eq_of_pow_eq_uniformizer {π : Kˣ}
    (hπ : IsUniformizer K π) {a b : ℕ} (hab : a.Coprime b) {x x' s s' : AlgebraicClosure K}
    (hx : x ^ a = algebraMap K (AlgebraicClosure K) π)
    (hx' : x' ^ a = algebraMap K (AlgebraicClosure K) π)
    (hs : s ^ b = algebraMap K (AlgebraicClosure K) π)
    (hs' : s' ^ b = algebraMap K (AlgebraicClosure K) π) :
    ∃ σ : Gal(AlgebraicClosure K/K), σ ∈ inertiaSubgroup K ∧ σ x = x' ∧ σ s = s' := by
  -- `x` and `s` are powers of one `a * b`-th root of the uniformizer, and so are `x'` and `s'`.
  obtain ⟨c, rfl, rfl⟩ := (pow_eq_pow_iff_of_coprime hab).1 (hx.trans hs.symm)
  obtain ⟨c', rfl, rfl⟩ := (pow_eq_pow_iff_of_coprime hab).1 (hx'.trans hs'.symm)
  rw [← pow_mul] at hx hx'
  obtain ⟨σ, hσ, rfl⟩ := exists_mem_inertiaSubgroup_apply_eq_of_pow_eq_uniformizer hπ hx hx'
  exact ⟨σ, hσ, map_pow σ c b, map_pow σ c a⟩

/-- **The inertia subgroup is closed** in the Krull topology. -/
theorem isClosed_inertiaSubgroup :
    IsClosed (inertiaSubgroup K : Set (Field.absoluteGaloisGroup K)) :=
  fixingSubgroup_isClosed_of_isAlgebraic _

/-- **The inertia subgroup is normal**, since `K^{ur}/K` is normal. -/
instance inertiaSubgroup_normal : (inertiaSubgroup K).Normal :=
  (maximalUnramifiedExtension K (AlgebraicClosure K)).fixingSubgroup_normal

/-- **The maximal unramified extension is cut out by inertia**: `K^{ur}` is the separable part of
the field fixed by `I_K`. The intersection with the separable closure cannot be dropped: in
positive characteristic every fixed field contains the purely inseparable closure of `K`, which is
ramified. -/
theorem maximalUnramifiedExtension_eq_fixedField_inf_separableClosure :
    maximalUnramifiedExtension K (AlgebraicClosure K) =
      fixedField (inertiaSubgroup K) ⊓ separableClosure K (AlgebraicClosure K) :=
  (fixedField_fixingSubgroup_inf_separableClosure (le_separableClosure K _ _)).symm

/-! ### The exact sequence `1 → I_K → G_K → Gal(K^{ur}/K) → 1` -/

/-- Restriction of automorphisms of `K^{alg}` to the maximal unramified extension, as a homomorphism
`G_K →* Gal(K^{ur}/K)`. It is `AlgEquiv.restrictNormalHom`, typed at `Field.absoluteGaloisGroup K`,
whose group structure is not reducibly that of `Gal(K^{alg}/K)`. -/
def restrictMaximalUnramifiedHom :
    Field.absoluteGaloisGroup K →* Gal(maximalUnramifiedExtension K (AlgebraicClosure K)/K) :=
  AlgEquiv.restrictNormalHom _

variable {K} in
/-- Restricting `σ` to `K^{ur}` agrees with `σ` on underlying elements: its value at `x ∈ K^{ur}`
is `σ x`. -/
@[simp]
theorem restrictMaximalUnramifiedHom_coe_apply (σ : Field.absoluteGaloisGroup K)
    (x : maximalUnramifiedExtension K (AlgebraicClosure K)) :
    (restrictMaximalUnramifiedHom K σ x : AlgebraicClosure K) =
      DFunLike.coe (F := Gal(AlgebraicClosure K/K)) σ (x : AlgebraicClosure K) :=
  AlgEquiv.restrictNormal_commutes _ _ x

/-- Restriction to `K^{ur}` is continuous. -/
theorem continuous_restrictMaximalUnramifiedHom : Continuous (restrictMaximalUnramifiedHom K) :=
  InfiniteGalois.restrictNormalHom_continuous _

/-- **Restriction to `K^{ur}` is surjective**: every automorphism of `K^{ur}/K` extends to
`K^{alg}`. -/
theorem restrictMaximalUnramifiedHom_surjective :
    Function.Surjective (restrictMaximalUnramifiedHom K) :=
  AlgEquiv.restrictNormalHom_surjective _

/-- **The inertia subgroup is the kernel of restriction to `K^{ur}`**. With
`TauCeti.restrictMaximalUnramifiedHom_surjective`, this is the exactness of
`1 → I_K → G_K → Gal(K^{ur}/K) → 1`. -/
theorem ker_restrictMaximalUnramifiedHom :
    (restrictMaximalUnramifiedHom K).ker = inertiaSubgroup K :=
  restrictNormalHom_ker _

/-- **The unramified quotient** `G_K ⧸ I_K` of the absolute Galois group. -/
abbrev unramifiedQuotient := Field.absoluteGaloisGroup K ⧸ inertiaSubgroup K

/-- The canonical quotient map from the absolute Galois group to its unramified quotient. -/
def unramifiedDegree : Field.absoluteGaloisGroup K →* unramifiedQuotient K :=
  QuotientGroup.mk' (inertiaSubgroup K)

/-- The unramified degree map sends `σ` to its coset in `G_K ⧸ I_K`. -/
theorem unramifiedDegree_apply (σ : Field.absoluteGaloisGroup K) :
    unramifiedDegree K σ = (σ : unramifiedQuotient K) :=
  (rfl)

/-- The unramified degree map `G_K → G_K ⧸ I_K` is surjective. -/
theorem unramifiedDegree_surjective : Function.Surjective (unramifiedDegree K) :=
  QuotientGroup.mk'_surjective _

/-- The unramified degree map `G_K → G_K ⧸ I_K` is continuous. -/
theorem continuous_unramifiedDegree : Continuous (unramifiedDegree K) :=
  continuous_quot_mk

/-- The kernel of the unramified degree map is the inertia subgroup. -/
theorem ker_unramifiedDegree : (unramifiedDegree K).ker = inertiaSubgroup K :=
  QuotientGroup.ker_mk' _

variable {K} in
/-- The unramified degree of `σ` is trivial exactly when `σ` lies in the inertia subgroup. -/
@[simp]
theorem unramifiedDegree_eq_one_iff {σ : Field.absoluteGaloisGroup K} :
    unramifiedDegree K σ = 1 ↔ σ ∈ inertiaSubgroup K :=
  QuotientGroup.eq_one_iff σ

/-- **The unramified quotient** of the absolute Galois group: restriction to the maximal unramified
extension induces an isomorphism of topological groups `G_K ⧸ I_K ≃ₜ* Gal(K^{ur}/K)`. -/
def quotientInertiaSubgroupEquiv :
    unramifiedQuotient K ≃ₜ*
      Gal(maximalUnramifiedExtension K (AlgebraicClosure K)/K) :=
  -- `inertiaSubgroup K` is by definition the fixing subgroup of `K^{ur}`.
  absoluteGaloisGroupQuotientEquiv K (maximalUnramifiedExtension K (AlgebraicClosure K))

variable {K} in
/-- Identifying the unramified quotient with `Gal(K^{ur}/K)` carries the unramified degree of `σ`
to its restriction to `K^{ur}`. -/
@[simp]
theorem quotientInertiaSubgroupEquiv_unramifiedDegree (σ : Field.absoluteGaloisGroup K) :
    quotientInertiaSubgroupEquiv K (unramifiedDegree K σ) =
      restrictMaximalUnramifiedHom K σ :=
  -- `restrictMaximalUnramifiedHom K` is by definition `AlgEquiv.restrictNormalHom`.
  absoluteGaloisGroupQuotientEquiv_mk σ

variable {K} in
/-- The inverse identification of `Gal(K^{ur}/K)` with the unramified quotient sends the
restriction of `σ` to `K^{ur}` back to the unramified degree of `σ`; with
`TauCeti.restrictMaximalUnramifiedHom_surjective` this computes it on every element. -/
@[simp]
theorem quotientInertiaSubgroupEquiv_symm_restrictMaximalUnramifiedHom
    (σ : Field.absoluteGaloisGroup K) :
    (quotientInertiaSubgroupEquiv K).symm (restrictMaximalUnramifiedHom K σ) =
      unramifiedDegree K σ :=
  -- `restrictMaximalUnramifiedHom K` is by definition `AlgEquiv.restrictNormalHom`.
  absoluteGaloisGroupQuotientEquiv_symm_restrictNormalHom σ

/-- **Inertia is not open in `G_K`.** Otherwise `G_K ⧸ I_K ≃ ℤ̂` would be finite, since `G_K` is
compact; but `ℤ` embeds into `ℤ̂`. -/
theorem not_isOpen_inertiaSubgroup :
    ¬ IsOpen (inertiaSubgroup K : Set (Field.absoluteGaloisGroup K)) := fun h ↦ by
  have := Subgroup.quotient_finite_of_isOpen (inertiaSubgroup K) h
  have : Finite zHat := .of_equiv _ ((quotientInertiaSubgroupEquiv K).toMulEquiv.trans
    (maximalUnramifiedGaloisGroupEquivZHat K (AlgebraicClosure K)).toMulEquiv).toEquiv
  have := Finite.of_injective _ (zHat.ofInt_injective.comp Multiplicative.ofAdd.injective)
  exact not_finite ℤ

variable {K} in
/-- **Unramified subextensions are those fixed by inertia.** A finite separable subextension `E` of
`K^{alg}/K`, with a structure of nonarchimedean local field compatible with `K`, is unramified over
`K` exactly when every element of the inertia subgroup fixes it.

Separability cannot be dropped: in positive characteristic a purely inseparable extension of `K`
is fixed by all of `G_K`, but it is ramified. -/
theorem inertiaSubgroup_le_fixingSubgroup_iff (E : IntermediateField K (AlgebraicClosure K))
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [ValuativeExtension K E]
    [Algebra.IsSeparable K E] :
    inertiaSubgroup K ≤ E.fixingSubgroup ↔ IsUnramified K E := by
  rw [← E.le_maximalUnramifiedExtension_iff]
  refine ⟨fun h ↦ ?_, fixingSubgroup_le⟩
  rw [maximalUnramifiedExtension_eq_fixedField_inf_separableClosure]
  exact le_inf ((le_fixedField_iff_le_fixingSubgroup _ E).2 h) (le_separableClosure K _ E)

/-! ### Inertia at finite level -/

variable {K} in
/-- **Inertia restricts into `G_0`.** The restriction of an element of the inertia subgroup `I_K`
to a finite normal subextension `L` of `K^{alg}/K` lies in the inertia group `G_0` of `L/K`. -/
theorem restrictNormal_mem_lowerRamificationGroup_zero
    (L : IntermediateField K (AlgebraicClosure K)) [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [ValuativeExtension K L] [FiniteDimensional K L] [Normal K L]
    {σ : Gal(AlgebraicClosure K/K)} (hσ : σ ∈ inertiaSubgroup K) :
    AlgEquiv.restrictNormal σ L ∈ LocalFieldsRamification.lowerRamificationGroup K L 0 := by
  rw [LocalFieldsRamification.mem_lowerRamificationGroup_iff]
  intro x
  set τ := AlgEquiv.restrictNormal σ L with hτ_def
  -- The Teichmüller representative `ω` of the residue of `x` is a root of `X^{q^f} − X`.
  set ω := teichmullerLift L (IsLocalRing.residue 𝒪[L] x)
  have hω : τ • ω = ω := by
    refine Subtype.ext (Subtype.ext ?_)
    rw [AlgEquiv.coe_smul_integerRing, hτ_def, AlgEquiv.restrictNormal_apply]
    refine (mem_inertiaSubgroup_iff_pow_natCard_pow_eq_self.1 hσ) _ (inertiaDegree K L)
      inertiaDegree_pos.ne' ?_
    rw [← natCard_residueField]
    exact_mod_cast congrArg (fun y : 𝒪[L] ↦ ((y : L) : AlgebraicClosure K))
      (teichmullerLift_pow_natCard L _)
  have hxω : x - ω ∈ 𝓂[L] := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, residue_teichmullerLift, sub_self]
  -- The Galois action preserves the maximal ideal.
  have hτxω : τ • (x - ω) ∈ 𝓂[L] := by
    have h : ((τ.maximalIdealEquiv ⟨x - ω, hxω⟩ : 𝓂[L]) : 𝒪[L]) = τ • (x - ω) :=
      Subtype.ext (by rw [AlgEquiv.coe_maximalIdealEquiv, AlgEquiv.coe_smul_integerRing])
    exact h ▸ (τ.maximalIdealEquiv ⟨x - ω, hxω⟩).property
  rw [zero_add, Int.toNat_one, pow_one, show τ • x - x = τ • (x - ω) - (x - ω) by
    rw [smul_sub, hω]
    ring]
  exact sub_mem hτxω hxω

/-! ### Arithmetic Frobenius lifts -/

/-- An **arithmetic Frobenius lift** is an element of the absolute Galois group of `K` whose
restriction to the maximal unramified extension is its arithmetic Frobenius
`TauCeti.maximalUnramifiedFrobenius`. By `TauCeti.isArithFrobeniusLift_iff` these are the
automorphisms of `K^{alg}` raising every root of every `X^{q^f} − X`, `f ≠ 0`, to the `q`-th
power. -/
def IsArithFrobeniusLift (σ : Field.absoluteGaloisGroup K) : Prop :=
  restrictMaximalUnramifiedHom K σ = maximalUnramifiedFrobenius K (AlgebraicClosure K)

variable {K}

/-- `σ` is an arithmetic Frobenius lift exactly when it restricts to the arithmetic Frobenius of
`K^{ur}`. -/
@[simp]
theorem isArithFrobeniusLift_def {σ : Field.absoluteGaloisGroup K} :
    IsArithFrobeniusLift K σ ↔
      restrictMaximalUnramifiedHom K σ = maximalUnramifiedFrobenius K (AlgebraicClosure K) :=
  Iff.rfl

/-- **Powers of Frobenius, through the roots of `X^{q^f} − X`.** An automorphism `σ` of `K^{alg}`
acts on the maximal unramified extension as the `n`-th power of arithmetic Frobenius exactly when it
raises every root of every polynomial `X^{q^f} − X` with `f ≠ 0` to the `q^n`-th power, where `q` is
the cardinality of the residue field of `K`. -/
theorem restrictMaximalUnramifiedHom_eq_frobenius_pow_iff {σ : Field.absoluteGaloisGroup K}
    {n : ℕ} :
    restrictMaximalUnramifiedHom K σ = maximalUnramifiedFrobenius K (AlgebraicClosure K) ^ n ↔
      ∀ (x : AlgebraicClosure K) (f : ℕ), f ≠ 0 → x ^ Nat.card 𝓀[K] ^ f = x →
        DFunLike.coe (F := Gal(AlgebraicClosure K/K)) σ x = x ^ Nat.card 𝓀[K] ^ n := by
  set M := maximalUnramifiedExtension K (AlgebraicClosure K)
  refine ⟨fun h x f hf hx ↦ ?_, fun h ↦ AlgEquiv.coe_toAlgHom_injective ?_⟩
  · -- A root of `X^{q^f} − X` lies in `K^{ur}`, where `σ` acts through its restriction.
    have hxM : x ∈ M := (maximalUnramifiedExtension_eq_adjoin K _).ge
      (subset_adjoin _ _ ⟨f, hf, hx⟩)
    have h' := congrArg Subtype.val (DFunLike.congr_fun h ⟨x, hxM⟩)
    rwa [restrictMaximalUnramifiedHom_coe_apply,
      maximalUnramifiedFrobenius_pow_apply_of_pow_natCard_pow_eq_self hf
        (Subtype.ext (by simpa using hx)), SubmonoidClass.coe_pow] at h'
  · -- Both automorphisms of `K^{ur}` agree on its generators, the roots of the `X^{q^f} − X`.
    refine algHom_ext_of_eq_adjoin K (maximalUnramifiedExtension_eq_adjoin K _)
      fun x ⟨f, hf, hx⟩ ↦ ?_
    set y : M := ⟨x, (maximalUnramifiedExtension_eq_adjoin K _).ge (subset_adjoin _ _ ⟨f, hf, hx⟩)⟩
    refine Subtype.ext ?_
    simp only [AlgEquiv.coe_toAlgHom]
    rw [restrictMaximalUnramifiedHom_coe_apply,
      maximalUnramifiedFrobenius_pow_apply_of_pow_natCard_pow_eq_self hf
        (x := y) (Subtype.ext (by simpa [y] using hx)), SubmonoidClass.coe_pow]
    exact h x f hf hx

/-- **Frobenius lifts, through the roots of `X^{q^f} − X`.** An automorphism of `K^{alg}` is an
arithmetic Frobenius lift exactly when it raises every root of every polynomial `X^{q^f} − X` with
`f ≠ 0` to the `q`-th power, where `q` is the cardinality of the residue field of `K`. -/
theorem isArithFrobeniusLift_iff {σ : Field.absoluteGaloisGroup K} :
    IsArithFrobeniusLift K σ ↔
      ∀ (x : AlgebraicClosure K) (f : ℕ), f ≠ 0 → x ^ Nat.card 𝓀[K] ^ f = x →
        DFunLike.coe (F := Gal(AlgebraicClosure K/K)) σ x = x ^ Nat.card 𝓀[K] := by
  simpa using restrictMaximalUnramifiedHom_eq_frobenius_pow_iff (σ := σ) (n := 1)

variable (K) in
/-- **Arithmetic Frobenius lifts exist**, since restriction to `K^{ur}` is surjective. -/
theorem exists_isArithFrobeniusLift : ∃ σ : Field.absoluteGaloisGroup K, IsArithFrobeniusLift K σ :=
  restrictMaximalUnramifiedHom_surjective K _

variable (K) in
/-- A chosen arithmetic Frobenius lift in the absolute Galois group of a nonarchimedean local
field (`TauCeti.exists_isArithFrobeniusLift`). -/
def arithFrobLift : Field.absoluteGaloisGroup K :=
  (exists_isArithFrobeniusLift K).choose

variable (K) in
theorem isArithFrobeniusLift_arithFrobLift : IsArithFrobeniusLift K (arithFrobLift K) :=
  (exists_isArithFrobeniusLift K).choose_spec

namespace IsArithFrobeniusLift

variable {σ : Field.absoluteGaloisGroup K}

/-- Given one arithmetic Frobenius lift `σ`, an element `τ` is another exactly when `σ⁻¹ τ` lies in
the inertia subgroup. -/
theorem isArithFrobeniusLift_iff_inv_mul_mem (hσ : IsArithFrobeniusLift K σ)
    {τ : Field.absoluteGaloisGroup K} :
    IsArithFrobeniusLift K τ ↔ σ⁻¹ * τ ∈ inertiaSubgroup K := by
  rw [← ker_restrictMaximalUnramifiedHom, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one,
    isArithFrobeniusLift_def.1 hσ, isArithFrobeniusLift_def, eq_comm]

/-- **A Frobenius lift raises roots of unity of order prime to `p` to the `q`-th power.** If `m`
is prime to the residue characteristic of `K`, every `m`-th root of unity `ζ` of `K^{alg}` is a
root of `X^{q^{φ(m)}} − X`, so an arithmetic Frobenius lift sends it to `ζ ^ q`. -/
theorem apply_of_pow_eq_one (hσ : IsArithFrobeniusLift K σ) {m : ℕ}
    (hm : m.Coprime (ringChar 𝓀[K])) {ζ : AlgebraicClosure K} (hζ : ζ ^ m = 1) :
    DFunLike.coe (F := Gal(AlgebraicClosure K/K)) σ ζ = ζ ^ Nat.card 𝓀[K] := by
  -- `q` is a power of `p`, hence prime to `m`.
  have hq : (Nat.card 𝓀[K]).Coprime m := by
    let _ := Fintype.ofFinite 𝓀[K]
    obtain ⟨d, -, hd⟩ := FiniteField.card 𝓀[K] (ringChar 𝓀[K])
    rw [Nat.card_eq_fintype_card, hd]
    exact hm.symm.pow_left _
  exact isArithFrobeniusLift_iff.1 hσ ζ m.totient
    (Nat.totient_pos.2 (Nat.pos_of_ne_zero (ne_zero_of_coprime_ringChar hm))).ne'
    (pow_pow_totient_eq_self hq hζ)

/-- **A Frobenius lift restricts to the Frobenius of each finite unramified level.** On the
unramified extension `K_f` of degree `f` inside `K^{alg}`, an arithmetic Frobenius lift acts as the
arithmetic Frobenius of `K_f / K`. This holds for any structure of nonarchimedean local field on
`K_f` compatible with `K`. -/
theorem restrictNormalHom_unramifiedExtension_eq_frobeniusAlgEquiv
    (hσ : IsArithFrobeniusLift K σ) {f : ℕ}
    [ValuativeRel (unramifiedExtension K (AlgebraicClosure K) f)]
    [TopologicalSpace (unramifiedExtension K (AlgebraicClosure K) f)]
    [IsNonarchimedeanLocalField (unramifiedExtension K (AlgebraicClosure K) f)]
    [ValuativeExtension K (unramifiedExtension K (AlgebraicClosure K) f)]
    [IsUnramified K (unramifiedExtension K (AlgebraicClosure K) f)] :
    AlgEquiv.restrictNormalHom (unramifiedExtension K (AlgebraicClosure K) f) σ =
      frobeniusAlgEquiv (K := K) (L := unramifiedExtension K (AlgebraicClosure K) f) := by
  ext ⟨x, hx⟩
  refine (AlgEquiv.restrictNormalHom_apply _ σ _).trans ?_
  rw [← coe_maximalUnramifiedFrobenius_apply_of_mem hx, ← isArithFrobeniusLift_def.1 hσ,
    restrictMaximalUnramifiedHom_coe_apply]

/-- **A Frobenius lift generates the Galois group of each finite unramified level.** The
restriction of an arithmetic Frobenius lift to the unramified extension `K_f` of degree `f`
inside `K^{alg}` generates `Gal(K_f/K)`; for `f = 0` the extension is `K` itself and the group is
trivial. -/
theorem zpowers_restrictNormalHom_unramifiedExtension (hσ : IsArithFrobeniusLift K σ) {f : ℕ} :
    Subgroup.zpowers
      (AlgEquiv.restrictNormalHom (unramifiedExtension K (AlgebraicClosure K) f) σ) = ⊤ := by
  set F := unramifiedExtension K (AlgebraicClosure K) f
  let := algebraicExtensionValuativeRel K F
  let := algebraicExtensionNormedFieldTopology K F
  have := finiteExtension_isNonarchimedeanLocalField K F
  have := algebraicExtension_valuativeExtension K F
  have : IsUnramified K F := isUnramified_unramifiedExtension
  rw [hσ.restrictNormalHom_unramifiedExtension_eq_frobeniusAlgEquiv, zpowers_frobeniusAlgEquiv]

/-- **A Frobenius lift has order `d` on the unramified extension of degree `d`.** On the
unramified extension `K_d` of degree `d ≠ 0` inside `K^{alg}`, a power `σ ^ n` of an arithmetic
Frobenius lift `σ` fixes `K_d` exactly when `d ∣ n`. -/
theorem zpow_mem_fixingSubgroup_unramifiedExtension_iff {σ : Gal(AlgebraicClosure K/K)}
    (hσ : IsArithFrobeniusLift K σ) {d : ℕ} (hd : d ≠ 0) (n : ℤ) :
    σ ^ n ∈ (unramifiedExtension K (AlgebraicClosure K) d).fixingSubgroup ↔ (d : ℤ) ∣ n := by
  set F := unramifiedExtension K (AlgebraicClosure K) d
  -- `Gal(K_d/K)` has order `d` and is generated by the restriction of `σ`.
  have horder : orderOf (AlgEquiv.restrictNormalHom F σ) = d := by
    rw [orderOf_eq_card_of_zpowers_eq_top hσ.zpowers_restrictNormalHom_unramifiedExtension,
      IsGalois.card_aut_eq_finrank, finrank_unramifiedExtension hd]
  rw [← restrictNormalHom_ker, MonoidHom.mem_ker, map_zpow, ← orderOf_dvd_iff_zpow_eq_one,
    horder]

/-- **A Frobenius lift acts on finite residue fields as the `q`-th power map.** Let `j` embed a
finite extension `L/K` of local fields in `K^{alg}`. If an automorphism `g` of `L/K` is induced by
an arithmetic Frobenius lift along `j`, then it acts on the residue field of `L` by `x ↦ x ^ q`,
where `q` is the cardinality of the residue field of `K`. -/
theorem smul_residueField_eq_pow {σ : Gal(AlgebraicClosure K/K)} (hσ : IsArithFrobeniusLift K σ)
    {L : Type*} [Field L] [Algebra K L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [ValuativeExtension K L] [FiniteDimensional K L]
    (j : L →ₐ[K] AlgebraicClosure K) {g : Gal(L/K)} (hg : ∀ y, j (g y) = σ (j y)) (x : 𝓀[L]) :
    g • x = x ^ Nat.card 𝓀[K] := by
  have hj : Function.Injective j := j.injective
  -- The Teichmüller representative `ω` of `x` is a root of `X^{q^f} − X`, so `σ ω = ω ^ q`.
  set ω := teichmullerLift L x
  have hω : g • ω = ω ^ Nat.card 𝓀[K] := by
    refine Subtype.ext (hj ?_)
    rw [AlgEquiv.coe_smul_integerRing, hg]
    refine (isArithFrobeniusLift_iff.1 hσ _ (inertiaDegree K L) inertiaDegree_pos.ne' ?_).trans
      (by simp)
    rw [← natCard_residueField, ← map_pow, ← SubmonoidClass.coe_pow, teichmullerLift_pow_natCard]
  rw [← residue_teichmullerLift L x, ← IsLocalRing.ResidueField.residue_smul, hω, map_pow]

/-- The restriction of an arithmetic Frobenius lift to a finite normal subextension `L` of
`K^{alg}/K` acts on the residue field of `L` by `x ↦ x ^ q`, where `q` is the cardinality of the
residue field of `K`. -/
theorem restrictNormal_smul_residueField_eq_pow {σ : Gal(AlgebraicClosure K/K)}
    (hσ : IsArithFrobeniusLift K σ)
    (L : IntermediateField K (AlgebraicClosure K)) [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [ValuativeExtension K L] [FiniteDimensional K L] [Normal K L]
    (x : 𝓀[L]) :
    AlgEquiv.restrictNormal σ L • x = x ^ Nat.card 𝓀[K] :=
  hσ.smul_residueField_eq_pow L.val (AlgEquiv.restrictNormal_commutes σ L) x

/-- **The arithmetic Frobenius lifts form a left coset of the inertia subgroup**: they are the
elements of `σ I_K`, for any one of them `σ`. -/
theorem setOf_eq_leftCoset (hσ : IsArithFrobeniusLift K σ) :
    {τ | IsArithFrobeniusLift K τ} = σ • (inertiaSubgroup K : Set (Field.absoluteGaloisGroup K)) :=
  Set.ext fun _ ↦ (hσ.isArithFrobeniusLift_iff_inv_mul_mem).trans (mem_leftCoset_iff σ).symm

/-- **A Frobenius lift and inertia generate the absolute Galois group topologically**: the closure
of the subgroup generated by an arithmetic Frobenius lift and the inertia subgroup is `G_K`. -/
theorem topologicalClosure_zpowers_sup_inertiaSubgroup (hσ : IsArithFrobeniusLift K σ) :
    (Subgroup.zpowers σ ⊔ inertiaSubgroup K).topologicalClosure = ⊤ := by
  set r := restrictMaximalUnramifiedHom K
  set C := (Subgroup.zpowers σ ⊔ inertiaSubgroup K).topologicalClosure
  have : T2Space Gal(maximalUnramifiedExtension K (AlgebraicClosure K)/K) := krullTopology_t2
  have hker : r.ker ≤ C := by
    rw [ker_restrictMaximalUnramifiedHom]
    exact le_sup_right.trans (Subgroup.le_topologicalClosure _)
  -- Restriction carries the compact closure onto the closure of the image, which contains
  -- Frobenius and is therefore the whole Galois group.
  have hmap : C.map r = ⊤ := by
    rw [r.map_topologicalClosure (continuous_restrictMaximalUnramifiedHom K) _
      (Subgroup.isClosed_topologicalClosure _).isCompact]
    refine top_le_iff.1 ?_
    rw [← topologicalClosure_zpowers_maximalUnramifiedFrobenius]
    exact Subgroup.topologicalClosure_mono (by
      rw [Subgroup.zpowers_le, ← isArithFrobeniusLift_def.1 hσ]
      exact Subgroup.mem_map_of_mem r
        (le_sup_left (b := inertiaSubgroup K) (Subgroup.mem_zpowers σ)))
  rw [← Subgroup.comap_map_eq_self hker, hmap, Subgroup.comap_top]

/-- **A point fixed by inertia and by a Frobenius lift is fixed by `G_K`.** Let `G_K` act on a type
`X`, and let `x : X` have closed stabilizer, for instance an open one. If `x` is fixed by inertia
and by one arithmetic Frobenius lift, then it is fixed by all of `G_K`. -/
theorem smul_eq_self_of_forall_mem_inertiaSubgroup {X : Type*}
    [MulAction (Field.absoluteGaloisGroup K) X] {x : X} (hσ : IsArithFrobeniusLift K σ)
    (hx : IsClosed (MulAction.stabilizer (Field.absoluteGaloisGroup K) x :
      Set (Field.absoluteGaloisGroup K)))
    (hI : ∀ g ∈ inertiaSubgroup K, g • x = x) (hσx : σ • x = x)
    (g : Field.absoluteGaloisGroup K) : g • x = x := by
  have hle : Subgroup.zpowers σ ⊔ inertiaSubgroup K ≤ MulAction.stabilizer _ x :=
    sup_le (Subgroup.zpowers_le.2 (MulAction.mem_stabilizer_iff.2 hσx))
      fun g hg ↦ MulAction.mem_stabilizer_iff.2 (hI g hg)
  have htop := Subgroup.topologicalClosure_minimal _ hle hx
  rw [hσ.topologicalClosure_zpowers_sup_inertiaSubgroup] at htop
  exact MulAction.mem_stabilizer_iff.1 (htop (Subgroup.mem_top g))

/-- **A vector fixed by inertia and by a Frobenius lift is fixed by `G_K`**, for a linear action
`r` of `G_K` on `V`. If the set of elements of `G_K` fixing `v` is closed, for instance because `r`
is locally constant, and `v` is fixed by inertia and by one arithmetic Frobenius lift, then it is
fixed by all of `G_K`. -/
theorem apply_eq_self_of_forall_mem_inertiaSubgroup {R V : Type*} [Semiring R] [AddCommMonoid V]
    [Module R V] {r : Field.absoluteGaloisGroup K →* Module.End R V} {v : V}
    (hσ : IsArithFrobeniusLift K σ) (hv : IsClosed {g | r g v = v})
    (hI : ∀ g ∈ inertiaSubgroup K, r g v = v) (hσv : r σ v = v) (g : Field.absoluteGaloisGroup K) :
    r g v = v := by
  let := MulAction.compHom V r
  have hs (g : Field.absoluteGaloisGroup K) : g • v = r g v := by
    rw [MulAction.compHom_smul_def, Module.End.smul_def]
  have hv' : IsClosed (MulAction.stabilizer (Field.absoluteGaloisGroup K) v :
      Set (Field.absoluteGaloisGroup K)) := by
    convert hv using 1
    ext g
    rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, hs, Set.mem_ofPred_eq]
  simp only [← hs] at hI hσv ⊢
  exact hσ.smul_eq_self_of_forall_mem_inertiaSubgroup hv' hI hσv g

end IsArithFrobeniusLift

end TauCeti

/-! ### The unramified projection to `ℤ̂` -/

namespace TauCeti

universe u

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The identification `G_K ⧸ I_K ≃ₜ* ℤ̂` of the unramified quotient with the profinite integers,
through `Gal(K^{ur}/K)`. -/
def unramifiedQuotientEquivZHat : unramifiedQuotient K ≃ₜ* zHat.{u} :=
  (quotientInertiaSubgroupEquiv K).trans
    (maximalUnramifiedGaloisGroupEquivZHat K (AlgebraicClosure K))

/-- **The unramified projection** `G_K →ₜ* ℤ̂`: restriction to the maximal unramified extension
`K^{ur}`, followed by the identification `Gal(K^{ur}/K) ≃ₜ* ℤ̂` sending arithmetic Frobenius to
`zHat.gen`. -/
def unramifiedZHatHom : Field.absoluteGaloisGroup K →ₜ* zHat.{u} :=
  (maximalUnramifiedGaloisGroupEquivZHat K (AlgebraicClosure K)).toContinuousMonoidHom.comp
    ⟨restrictMaximalUnramifiedHom K, continuous_restrictMaximalUnramifiedHom K⟩

variable {K}

/-- The unramified projection of `σ` is the image in `ℤ̂` of the restriction of `σ` to `K^{ur}`. -/
theorem unramifiedZHatHom_apply (σ : Field.absoluteGaloisGroup K) :
    unramifiedZHatHom K σ =
      maximalUnramifiedGaloisGroupEquivZHat K (AlgebraicClosure K)
        (restrictMaximalUnramifiedHom K σ) :=
  (rfl)

/-- Identifying the unramified quotient with `ℤ̂` carries the unramified degree of `σ` to its
unramified projection. -/
@[simp]
theorem unramifiedQuotientEquivZHat_unramifiedDegree (σ : Field.absoluteGaloisGroup K) :
    unramifiedQuotientEquivZHat K (unramifiedDegree K σ) = unramifiedZHatHom K σ := by
  rw [unramifiedQuotientEquivZHat, ContinuousMulEquiv.trans_apply,
    quotientInertiaSubgroupEquiv_unramifiedDegree, unramifiedZHatHom_apply]

/-- Read back in `G_K ⧸ I_K`, the unramified projection of `σ` is its unramified degree. -/
@[simp]
theorem unramifiedQuotientEquivZHat_symm_unramifiedZHatHom (σ : Field.absoluteGaloisGroup K) :
    (unramifiedQuotientEquivZHat K).symm (unramifiedZHatHom K σ) = unramifiedDegree K σ := by
  rw [← unramifiedQuotientEquivZHat_unramifiedDegree, ContinuousMulEquiv.symm_apply_apply]

/-- The unramified projection of `σ` is trivial exactly when `σ` lies in the inertia subgroup. -/
@[simp]
theorem unramifiedZHatHom_eq_one_iff {σ : Field.absoluteGaloisGroup K} :
    unramifiedZHatHom K σ = 1 ↔ σ ∈ inertiaSubgroup K := by
  rw [unramifiedZHatHom_apply,
    map_eq_one_iff _ (maximalUnramifiedGaloisGroupEquivZHat K (AlgebraicClosure K)).injective,
    ← MonoidHom.mem_ker, ker_restrictMaximalUnramifiedHom]

/-- **Arithmetic normalization.** The unramified projection of `σ` is `zHat.gen` exactly when `σ`
is an arithmetic Frobenius lift. -/
@[simp]
theorem unramifiedZHatHom_eq_gen_iff {σ : Field.absoluteGaloisGroup K} :
    unramifiedZHatHom K σ = zHat.gen ↔ IsArithFrobeniusLift K σ := by
  rw [unramifiedZHatHom_apply, isArithFrobeniusLift_def,
    ← maximalUnramifiedGaloisGroupEquivZHat_apply_frobenius K (AlgebraicClosure K),
    EmbeddingLike.apply_eq_iff_eq]

/-- The unramified projection sends every arithmetic Frobenius lift to the generator of `ℤ̂`. -/
theorem unramifiedZHatHom_apply_of_isArithFrobeniusLift {σ : Field.absoluteGaloisGroup K}
    (hσ : IsArithFrobeniusLift K σ) : unramifiedZHatHom K σ = zHat.gen :=
  unramifiedZHatHom_eq_gen_iff.2 hσ

/-- **Geometric normalization.** The class of `Φ` in `G_K ⧸ I_K ≃ ℤ̂` is the inverse of the class of
`zHat.gen` exactly when `Φ⁻¹` is an arithmetic Frobenius lift. -/
theorem unramifiedDegree_eq_symm_gen_inv_iff {Φ : Field.absoluteGaloisGroup K} :
    unramifiedDegree K Φ = ((unramifiedQuotientEquivZHat K).symm zHat.gen)⁻¹ ↔
      IsArithFrobeniusLift K Φ⁻¹ := by
  rw [← inv_inj, inv_inv, ← map_inv, ContinuousMulEquiv.eq_symm_apply,
    unramifiedQuotientEquivZHat_unramifiedDegree, unramifiedZHatHom_eq_gen_iff]

variable (K) in
/-- The unramified projection sends the chosen Frobenius lift `arithFrobLift K` to the generator
of `ℤ̂`. -/
@[simp]
theorem unramifiedZHatHom_arithFrobLift : unramifiedZHatHom K (arithFrobLift K) = zHat.gen :=
  unramifiedZHatHom_apply_of_isArithFrobeniusLift (isArithFrobeniusLift_arithFrobLift K)

variable (K)

/-- **The kernel of the unramified projection** `G_K → ℤ̂` is the inertia subgroup. -/
theorem ker_unramifiedZHatHom : (unramifiedZHatHom K).toMonoidHom.ker = inertiaSubgroup K := by
  ext σ
  exact unramifiedZHatHom_eq_one_iff

/-- **The unramified projection `G_K → ℤ̂` is surjective.** -/
theorem unramifiedZHatHom_surjective : Function.Surjective (unramifiedZHatHom K) := by
  intro z
  obtain ⟨σ, hσ⟩ := restrictMaximalUnramifiedHom_surjective K
    ((maximalUnramifiedGaloisGroupEquivZHat K (AlgebraicClosure K)).symm z)
  exact ⟨σ, by rw [unramifiedZHatHom_apply, hσ, ContinuousMulEquiv.apply_symm_apply]⟩

variable {K}

/-- **Unramified homomorphisms factor through `ℤ̂`.** A continuous homomorphism on `G_K` that is
trivial on the inertia subgroup is a continuous homomorphism on `ℤ̂` composed with the unramified
projection. -/
theorem exists_eq_comp_unramifiedZHatHom {M : Type*} [Monoid M] [TopologicalSpace M]
    (χ : Field.absoluteGaloisGroup K →ₜ* M) (hχ : ∀ σ ∈ inertiaSubgroup K, χ σ = 1) :
    ∃ ψ : zHat.{u} →ₜ* M, χ = ψ.comp (unramifiedZHatHom K) := by
  refine ⟨(ContinuousMonoidHom.quotientLift χ (inertiaSubgroup K)
    fun σ hσ ↦ MonoidHom.mem_ker.2 (hχ σ hσ)).comp
    ((unramifiedQuotientEquivZHat K).symm).toContinuousMonoidHom, ?_⟩
  ext σ
  simp [unramifiedDegree_apply]

end TauCeti
