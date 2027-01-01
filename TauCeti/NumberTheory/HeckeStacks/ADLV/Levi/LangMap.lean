/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.LoopQuotient
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Kronecker
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Spherical
public import TauCeti.RingTheory.Isocrystal.DecentBasis
public import TauCeti.RingTheory.WittVector.FractionRing
import TauCeti.Algebra.Module.LinearMap.Semilinear.Tower
import TauCeti.Algebra.Order.BigOperators.Sum.PosPart
import TauCeti.LinearAlgebra.FiniteDimensional.Semilinear
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CoefficientLattice
import TauCeti.NumberTheory.HeckeStacks.ADLV.FieldExtension
import TauCeti.RingTheory.AdicCompletion.Semilinear.FixedPoints
import TauCeti.RingTheory.DiscreteValuationRing.DifferenceEquation
import TauCeti.RingTheory.DiscreteValuationRing.Valuation
import TauCeti.RingTheory.Isocrystal.DecentBasis.BlockSlopes
import TauCeti.RingTheory.Isocrystal.DecentBasis.Hom
import TauCeti.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.MapEquiv
import TauCeti.RingTheory.WittVector.ResidueField

/-!
# The dimension of preimages under the twisted Lang map of a unipotent radical

Let `k` be an algebraically closed field of characteristic `p`. For a perfect `k`-algebra `S` let
`𝕃 S = W(S)[1/p]`, and let `σ = φ ^ r` be a nontrivial power of the Frobenius. For `b ∈ GL_ι(𝕃 k)`
this file studies the map `f(x) = b σ(x) - x` of the loop space `S ↦ (𝕃 S)^ι`. If the isocrystal
`x ↦ b σ(x)` has the Newton slopes `ν i`, then `f` is surjective over algebraically closed fields,
and `dim f⁻¹(Y) - dim Y = ∑ i, min (ν i) 0` for subsets `Y` which are stable under a lattice. Here
and below we assume that whether a point over a perfect field lies in `Y` can be tested over any
perfect extension field.

Let `P = M N` be a maximal parabolic subgroup of `GL_(m+n)` and let `b = diag(A, D)` be in `M`. The
unipotent radical `N` consists of the matrices `u(X) = (1 X; 0 1)`, and the Lang map of `N` twisted
by `b`, which is `u ↦ u⁻¹ b σ(u) b⁻¹`, sends `u(X)` to `u(A σ(X) D⁻¹ - X)`
(`Matrix.GeneralLinearGroup.twistedConjugate_upperBlockGL_mul_inv`). So it is the map `f` for the
isocrystal `X ↦ A σ(X) D⁻¹`. Here a matrix `X` is identified with the vector `vec X` of its entries,
which is indexed by pairs of a column and a row, and the isocrystal is `x ↦ b' σ(x)` for
`b' = (D⁻¹)ᵀ ⊗ A` (`TauCeti.ADLV.wittFrobeniusMulVec_inverseTranspose_kronecker_vec`). The slopes of
this isocrystal are the pairings `ν i - μ j` of the roots of `N` with the Newton point of `b`, and
the correction is the sum of their negative parts. For `GL_2` and `ν - μ = ±2` it is `0` and `-2`.

The dimensions are those of subfunctors of the quotients `S ↦ (𝕃 S)^ι ⧸ Λ_S` by lattices
(`TauCeti.AffineGrassmannian.wittLoopQuotientFunctor`). If `Λ' ≤ Λ` and `b σ(Λ') ≤ Λ`, then `f`
induces a map from the quotient by `Λ'` to that by `Λ`. The dimension relative to `Λ'` exceeds that
relative to `Λ` by the length of `Λ ⧸ Λ'`. So the formula above says that the preimage of `Y` in the
quotient by `Λ'` has dimension `dim Y + length (Λ ⧸ Λ') + ∑ i, min (ν i) 0`, for a subfunctor `Y` of
the quotient by `Λ` whose inclusion is a fieldwise embedding
(`TauCeti.FunctorOfPoints.Perfect.IsFieldwiseEmbedding`).

For the proof choose vectors `e i` which span `(𝕃 k)^ι` and which `x ↦ b σ(x)` permutes up to powers
of `p`. Let `Λ₀` be the lattice spanned by the `e i`, and let `Λ₀'` be spanned by the multiples
`p ^ c e i`, where `p ^ c` is the denominator of `b σ(e i)`. Then `f` maps `Λ₀'` onto `Λ₀` over
every algebraically closed field. The kernel of `f` is defined over `k`, so `f` preserves the
dimension for this pair of lattices. Other lattices are compared with these.

## Main definitions

* `TauCeti.ADLV.wittLangMap`: the map `x ↦ b σ(x) - x` from the quotient by `Λ'` to that by `Λ`.

## Main results

* `TauCeti.ADLV.surjective_wittFrobeniusMulVec_sub_id`: the map `x ↦ b σ(x) - x` is surjective on
  `(𝕃 K)^ι` for an algebraically closed field `K`.
* `TauCeti.ADLV.wittLangMap_app_surjective`: so `TauCeti.ADLV.wittLangMap` is surjective on points
  over algebraically closed fields.
* `TauCeti.ADLV.dimension_preimage_wittLangMap_add`: if the inclusion of a subfunctor `Y` is a
  fieldwise embedding, then its preimage under the twisted Lang map has dimension
  `dim Y + length (Λ ⧸ Λ') - d`, where `d = ∑ i, max (-ν i) 0` for the Newton slopes `ν i`.
* `TauCeti.ADLV.wittFrobeniusMulVec_inverseTranspose_kronecker_vec`: the map `X ↦ A σ(X) D⁻¹` on
  matrices is of the form `x ↦ b σ(x)`.
* `TauCeti.ADLV.dimension_preimage_wittLangMap_inverseTranspose_kronecker_add`: the case of the
  unipotent radical of a maximal parabolic subgroup of `GL_(m+n)`, where the slopes are `ν i - μ j`.

## References

* U. Görtz, T. Haines, R. Kottwitz, D. Reuman, *Dimensions of some affine Deligne–Lusztig
  varieties*, Ann. Sci. École Norm. Sup. 39 (2006), Proposition 5.3.1.
* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math. 185
  (2017), proof of Theorem 3.1.
-/

public section

open CategoryTheory CommAlgCat Matrix TauCeti.CommAlgCat TauCeti.FunctorOfPoints.Perfect

namespace TauCeti.ADLV

open AffineGrassmannian ProjectiveLattice

universe w v u

variable {p : ℕ} [Fact p.Prime]

local notation "𝕎" => WittVector p
local notation "𝕃" R:max => Localization.Away (p : WittVector p R)

/-! ### The twisted Lang map -/

section LangMap

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {k : Type u} [CommRing k]

/-- **The twisted Lang map is surjective.** Over an algebraically closed field `K` of characteristic
`p`, every vector over `W(K)[1/p]` is of the form `b σ(x) - x`, for `σ = φ ^ r` with `r ≠ 0`. -/
theorem surjective_wittFrobeniusMulVec_sub_id {r : ℕ} (hr : r ≠ 0) (b : GL ι (𝕃 k))
    (K : Type*) [Field K] [IsAlgClosed K] [CharP K p] [Algebra k K] :
    Function.Surjective fun x ↦ wittFrobeniusMulVec r b K x - x := by
  let := IsFractionRing.toField (𝕎 K) (K := 𝕃 K)
  rw [wittFrobeniusMulVec_def]
  exact LinearMap.surjective_sub_id_of_surjective_sum_mul_iterate (fun s a ha ↦
    TauCeti.IsDiscreteValuationRing.surjective_sum_mul_iterate
      (Localization.awayNatCastMap_algebraMap p _) hr (WittVector.residue_frobenius_pow r)
      (WittVector.irreducible p) (map_natCast _ p) s a ha) _

variable [FaithfulSMul (WittVector p k) (Localization.Away (p : WittVector p k))]
  {Λ Λ' : ProjectiveLattice (WittVector p k) (Localization.Away (p : WittVector p k))
    (ι → Localization.Away (p : WittVector p k))} {r : ℕ}
  {b : GL ι (Localization.Away (p : WittVector p k))}

/-- The map `x ↦ b σ(x) - x` between the quotients by the base changes of `Λ'` and `Λ`, over a
single algebra. -/
private noncomputable def wittLangMapAux (h : Λ' ≤ Λ) (hb : wittFrobeniusTwist r b Λ' ≤ Λ)
    (S : Type*) [CommRing S] [Algebra k S] [FaithfulSMul (𝕎 S) (𝕃 S)]
    (x : (ι → 𝕃 S) ⧸ (Λ'.awayNatCastBaseChange (WittVector.map (algebraMap k S))).toSubmodule) :
    (ι → 𝕃 S) ⧸ (Λ.awayNatCastBaseChange (WittVector.map (algebraMap k S))).toSubmodule :=
  Submodule.mapQ _ _ ((wittFrobeniusMulVec r b S).restrictScalarsₛₗ
      (Localization.awayNatCastMap_algebraMap p _)) (fun x hx ↦ by
        rw [Submodule.mem_comap, LinearMap.restrictScalarsₛₗ_apply]
        exact wittFrobeniusMulVec_mem hb hx) x -
    Submodule.factor (toSubmodule_le_toSubmodule.2 (awayNatCastBaseChange_mono _ h)) x

/-- The value of `wittLangMapAux` on a class. -/
private theorem wittLangMapAux_mk (h : Λ' ≤ Λ) (hb : wittFrobeniusTwist r b Λ' ≤ Λ)
    (S : Type*) [CommRing S] [Algebra k S] [FaithfulSMul (𝕎 S) (𝕃 S)] (x : ι → 𝕃 S) :
    wittLangMapAux h hb S (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (wittFrobeniusMulVec r b S x - x) := by
  rw [wittLangMapAux, Submodule.mapQ_apply, LinearMap.restrictScalarsₛₗ_apply,
    Submodule.Quotient.mk_sub]
  exact congrArg _ (Submodule.factor_mk _ x)

/-- **The twisted Lang map.** If `Λ' ≤ Λ` and `b σ(Λ') ≤ Λ`, then `x ↦ b σ(x) - x` induces a map
from `S ↦ (𝕃 S)^ι ⧸ Λ'_S` to `S ↦ (𝕃 S)^ι ⧸ Λ_S`. -/
noncomputable def wittLangMap (h : Λ' ≤ Λ) (hb : wittFrobeniusTwist r b Λ' ≤ Λ) :
    wittLoopQuotientFunctor.{w} Λ' ⟶ wittLoopQuotientFunctor Λ where
  app S := ↾wittLangMapAux h hb S.obj
  naturality S T f := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      wittLoopQuotientFunctor_map_mk]
    -- `rw` does not see that the components of this map are `wittLangMapAux`
    refine (wittLangMapAux_mk h hb T.obj _).trans (Eq.trans ?_
      (congrArg ((wittLoopQuotientFunctor Λ).map f) (wittLangMapAux_mk h hb S.obj x)).symm)
    rw [wittLoopQuotientFunctor_map_mk, map_sub, compLeft_wittFrobeniusMulVec f.hom.hom]

/-- The twisted Lang map sends the class of `x` to the class of `b σ(x) - x`. -/
@[simp]
theorem wittLangMap_app_mk (h : Λ' ≤ Λ) (hb : wittFrobeniusTwist r b Λ' ≤ Λ)
    {S : PerfectFpAlgCat.{w} p k} (x : ι → 𝕃 S.obj) :
    (wittLangMap h hb).app S (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (wittFrobeniusMulVec r b S.obj x - x) :=
  wittLangMapAux_mk h hb S.obj x

/-- **The twisted Lang map is surjective** on points over algebraically closed fields, for
`σ = φ ^ r` with `r ≠ 0`. -/
theorem wittLangMap_app_surjective (hr : r ≠ 0) (h : Λ' ≤ Λ) (hb : wittFrobeniusTwist r b Λ' ≤ Λ)
    (K : Type w) [Field K] [IsAlgClosed K] [Algebra k K]
    (hK : CommAlgCat.isPerfectFpAlgebra p (of k K)) :
    Function.Surjective ((wittLangMap h hb).app ⟨of k K, hK⟩) := by
  have : CharP K p := hK.charP_of_nontrivial
  intro y
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨x, rfl⟩ := surjective_wittFrobeniusMulVec_sub_id hr b K y
  refine ⟨Submodule.Quotient.mk x, ?_⟩
  rw [wittLangMap_app_mk]

/-- The twisted Lang maps for different pairs of lattices are compatible with the projections. -/
@[reassoc]
theorem wittLoopQuotientMap_comp_wittLangMap {Λ₀ Λ₀' : ProjectiveLattice (𝕎 k) (𝕃 k) (ι → 𝕃 k)}
    (h : Λ' ≤ Λ) (hb : wittFrobeniusTwist r b Λ' ≤ Λ) (h₀ : Λ₀' ≤ Λ₀)
    (hb₀ : wittFrobeniusTwist r b Λ₀' ≤ Λ₀) (hΛ : Λ₀ ≤ Λ) (hΛ' : Λ₀' ≤ Λ') :
    wittLoopQuotientMap.{w} hΛ' ≫ wittLangMap h hb =
      wittLangMap h₀ hb₀ ≫ wittLoopQuotientMap hΛ := by
  refine NatTrans.ext (funext fun S ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, wittLoopQuotientMap_app_mk, wittLangMap_app_mk,
    wittLangMap_app_mk, wittLoopQuotientMap_app_mk]

end LangMap

/-! ### Lattices on which the Lang map is surjective -/

section Field

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {k : Type u} [Field k] {r : ℕ}
  {b : GL ι (Localization.Away (p : WittVector p k))}
  {Λ Λ' : ProjectiveLattice (WittVector p k) (Localization.Away (p : WittVector p k))
    (ι → Localization.Away (p : WittVector p k))}

/-- Let `M` be an extension of the algebraically closed field `K`, and suppose that `x ↦ b σ(x) - x`
maps `Λ'` onto `Λ` over `M`. If `b σ(y) - y ∈ Λ`, then `y` is congruent modulo `Λ'` to a vector over
`K`, since it is the sum of an element of `Λ'` and a vector fixed by `bσ`. -/
private theorem exists_sub_compLeft_mem (hr : r ≠ 0) {K : Type*} [Field K] [IsAlgClosed K]
    [Algebra k K] (M : Type*) [Field M] [CharP M p] [Algebra k M] [Algebra K M]
    [IsScalarTower k K M]
    (hsurj : Set.SurjOn (fun x ↦ wittFrobeniusMulVec r b M x - x)
      (Λ'.awayNatCastBaseChange (WittVector.map (algebraMap k M)))
      (Λ.awayNatCastBaseChange (WittVector.map (algebraMap k M)))) {y : ι → 𝕃 M}
    (hy : wittFrobeniusMulVec r b M y - y ∈
      Λ.awayNatCastBaseChange (WittVector.map (algebraMap k M))) :
    ∃ c : ι → 𝕃 K, y - (Localization.awayNatCastMap p
      (WittVector.map (algebraMap K M))).compLeft ι c ∈
        Λ'.awayNatCastBaseChange (WittVector.map (algebraMap k M)) := by
  obtain ⟨z, hz, hzy⟩ := hsurj hy
  obtain ⟨c, hc⟩ := mem_range_compLeft_of_wittFrobeniusMulVec_eq hr M (b := wittMapGL K b)
    (x := y - z) (by
      rw [wittFrobeniusMulVec_wittMapGL, map_sub, sub_eq_sub_iff_sub_eq_sub]
      exact hzy.symm)
  exact ⟨c, by rwa [hc, sub_sub_cancel]⟩

/-- Suppose that `x ↦ b σ(x) - x` maps `Λ'` onto `Λ` over every algebraically closed field. If the
image of a class `x` over `L` is defined over an algebraically closed subfield `K`, then so is `x`.
This is checked over the algebraic closure of `L`. -/
private theorem mem_range_map_of_wittLangMap_mem_range [CharP k p] (hr : r ≠ 0) (h : Λ' ≤ Λ)
    (hb : wittFrobeniusTwist r b Λ' ≤ Λ)
    (hsurj : ∀ (K : Type w) [Field K] [IsAlgClosed K] [CharP K p] [Algebra k K],
      Set.SurjOn (fun x ↦ wittFrobeniusMulVec r b K x - x)
        (Λ'.awayNatCastBaseChange (WittVector.map (algebraMap k K)))
        (Λ.awayNatCastBaseChange (WittVector.map (algebraMap k K))))
    {K : Type w} [Field K] [IsAlgClosed K] [Algebra k K]
    (hK : CommAlgCat.isPerfectFpAlgebra p (of k K)) {L : PerfectFpAlgCat.{w} p k}
    (hL : IsField L.obj) (φ : ⟨of k K, hK⟩ ⟶ L) (x : (wittLoopQuotientFunctor Λ').obj L)
    (hx : (wittLangMap h hb).app L x ∈ Set.range ((wittLoopQuotientFunctor Λ).map φ)) :
    x ∈ Set.range ((wittLoopQuotientFunctor Λ').map φ) := by
  obtain ⟨L, _, _, _, _, _, rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hL
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y, hy⟩ := hx
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨x₀, rfl⟩ := surjective_wittFrobeniusMulVec_sub_id hr b K y
  -- Pass to the algebraic closure `M` of `L`.
  let M := AlgebraicClosure L
  have : CharP M p := charP_of_injective_algebraMap (algebraMap L M).injective p
  have hM : CommAlgCat.isPerfectFpAlgebra p (of k M) :=
    isPerfectFpAlgebra_of_perfectRing k M
  let ψ : L →ₐ[k] M := IsScalarTower.toAlgHom k L M
  let χ : K →ₐ[k] M := ψ.comp φ.hom.hom
  let := χ.toAlgebra
  have : IsScalarTower k K M := .of_algebraMap_eq' χ.comp_algebraMap.symm
  let j := (Localization.awayNatCastMap p
    (WittVector.map (p := p) (φ.hom.hom : K →+* L))).compLeft ι
  let j' := (Localization.awayNatCastMap p (WittVector.map (p := p) (ψ : L →+* M))).compLeft ι
  have hmem : wittFrobeniusMulVec r b M (j' (x - j x₀)) - j' (x - j x₀) ∈
      Λ.awayNatCastBaseChange (WittVector.map (algebraMap k M)) := by
    rw [wittLoopQuotientFunctor_map_mk, wittLangMap_app_mk, eq_comm,
      wittLoopQuotientFunctor_mk_eq_mk_iff] at hy
    have := compLeft_mem_awayNatCastBaseChange (WittVector.map (ψ : L →+* M)) hy
    rw [awayNatCastBaseChange_map_algebraMap] at this
    rw [← compLeft_wittFrobeniusMulVec ψ, ← map_sub, map_sub (wittFrobeniusMulVec r b L),
      ← compLeft_wittFrobeniusMulVec φ.hom.hom, sub_sub_sub_comm, ← map_sub j]
    exact this
  obtain ⟨c, hc⟩ := exists_sub_compLeft_mem (K := K) hr M (hsurj M) hmem
  refine ⟨Submodule.Quotient.mk (x₀ + c),
    (preservesFieldIntersections_wittLoopQuotientFunctor Λ').map_injective
      (L := ⟨of k M, hM⟩) (Field.toIsField L) (ObjectProperty.homMk (ofHom ψ)) ?_⟩
  have hχ : algebraMap K M = (ψ : L →+* M).comp (φ.hom.hom : K →+* L) :=
    (RingHom.algebraMap_toAlgebra χ.toRingHom).trans (AlgHom.comp_toRingHom ψ φ.hom.hom)
  rw [hχ, WittVector.map_comp, Localization.compLeft_awayNatCastMap_comp_apply] at hc
  rw [wittLoopQuotientFunctor_map_mk]
  -- `rw` does not see through the coercions of `ψ` as a morphism of algebras
  refine (wittLoopQuotientFunctor_map_mk _ _).trans
    (Eq.trans ?_ (wittLoopQuotientFunctor_map_mk _ _).symm)
  refine (wittLoopQuotientFunctor_mk_eq_mk_iff _ _).2 ?_
  have : j' (j (x₀ + c)) - j' x = -(j' (x - j x₀) - j' (j c)) := by
    rw [map_add, map_add, map_sub]
    abel
  exact (congrArg (· ∈ _) this).mpr (neg_mem hc)

/-- If `x ↦ b σ(x) - x` maps `Λ'` onto `Λ` over every algebraically closed field, then the twisted
Lang map for these lattices preserves the dimension of preimages. -/
private theorem dimension_preimage_wittLangMap_of_surjOn [CharP k p] (hr : r ≠ 0) (h : Λ' ≤ Λ)
    (hb : wittFrobeniusTwist r b Λ' ≤ Λ)
    (hsurj : ∀ (K : Type w) [Field K] [IsAlgClosed K] [CharP K p] [Algebra k K],
      Set.SurjOn (fun x ↦ wittFrobeniusMulVec r b K x - x)
        (Λ'.awayNatCastBaseChange (WittVector.map (algebraMap k K)))
        (Λ.awayNatCastBaseChange (WittVector.map (algebraMap k K))))
    {Y : Subfunctor (wittLoopQuotientFunctor.{w} Λ)} (hY : IsFieldwiseEmbedding Y.ι) :
    dimension (Y.preimage (wittLangMap h hb)).toFunctor = dimension Y.toFunctor := by
  refine dimension_preimage_eq hY (wittLangMap_app_surjective hr h hb) ?_
  intro K _ _ _ hK L hL φ x hx
  exact mem_range_map_of_wittLangMap_mem_range.{w, v, u} hr h hb hsurj hK hL φ x hx

/-- Let `x ↦ b σ(x)` have the Newton slopes `ν`. For two lattices there is an invertible matrix `g`
whose columns `e i` lie in both and satisfy `b σ(p ^ m' i • e i) = p ^ m i • e (τ i)` for a
permutation `τ`. There is a `τ`-stable set `s` of indices such that `m' i = 0` for `i ∈ s` and
`m i = 0` for `i ∉ s`. The sum of the `m' i` is that of the negative parts of the slopes. -/
private theorem exists_adapted_columns [IsAlgClosed k] [CharP k p] (hr : r ≠ 0) {ν : ι → ℚ}
    (hν : letI := IsFractionRing.toField (𝕎 k) (K := 𝕃 k)
      (b.val.mulVecSemilinear (Localization.awayNatCastMap p
        ((WittVector.frobenius : 𝕎 k →+* 𝕎 k) ^ r))).HasNewtonSlopes (p : 𝕃 k) ν)
    (Λ Λ' : ProjectiveLattice (𝕎 k) (𝕃 k) (ι → 𝕃 k)) :
    ∃ (g : GL ι (𝕃 k)) (τ : Equiv.Perm ι) (m m' : ι → ℕ) (s : Set ι),
      (∀ i, τ i ∈ s ↔ i ∈ s) ∧ (∀ i ∈ s, m' i = 0) ∧ (∀ i ∉ s, m i = 0) ∧
      ((∑ i, m' i : ℕ) : ℚ) = ∑ i, max (-ν i) 0 ∧
      (∀ i, wittFrobeniusMulVec r b k ((p : 𝕎 k) ^ m' i • g.val.col i) =
        (p : 𝕎 k) ^ m i • g.val.col (τ i)) ∧
      ∀ i, g.val.col i ∈ Λ ∧ g.val.col i ∈ Λ' := by
  let := IsFractionRing.toField (𝕎 k) (K := 𝕃 k)
  let σ := Localization.awayNatCastMap p ((WittVector.frobenius : 𝕎 k →+* 𝕎 k) ^ r)
  let Φ := b.val.mulVecSemilinear σ
  have hp : Irreducible (p : 𝕎 k) := WittVector.irreducible p
  have hσ (x : 𝕎 k) : σ (algebraMap _ _ x) = algebraMap _ _ _ :=
    Localization.awayNatCastMap_algebraMap p _ x
  have hσp : σ (p : 𝕃 k) = p := map_natCast _ p
  have hu := WittVector.isUniformizer_natCast_p_away p k
  have hΦ : Function.Injective Φ :=
    mulVecSemilinear_injective (RingHom.injective _) (mulVec_injective_of_isUnit b.isUnit)
  obtain ⟨S, hS, -⟩ := LinearMap.existsUnique_hasBlockSlopes (Φ := Φ) (p := p) hσ hr
    (WittVector.residue_frobenius_pow r) hp (map_natCast _ p) hΦ
  rw [map_natCast] at hS
  obtain ⟨e, τ, c, he, hτ, hc, hc', hsum⟩ := hS.exists_basis_perm_zpow
    (TauCeti.IsDiscreteValuationRing.valuation_map_eq_of_irreducible hσ
      (by rwa [map_natCast])) hu.ne_zero hu.val_lt_one.ne hσp hν
  obtain ⟨N, g, hg, hmem⟩ := GeneralLinearGroup.exists_col_eq_pow_smul_mem (p : 𝕎 k) e ![Λ, Λ']
  rw [map_natCast] at hg
  refine ⟨g, τ, fun i ↦ (c i).toNat, fun i ↦ (-c i).toNat, {i | 0 ≤ ν i}, fun i ↦ ?_,
    fun i hi ↦ ?_, fun i hi ↦ ?_, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [Set.mem_ofPred, Set.mem_ofPred, hτ]
  · have := hc i hi
    lia
  · have := hc' i (not_le.1 hi).le
    lia
  · rw [← Finset.univ.sum_max_neg_eq_of_sum_filter_eq (fun i _ hi ↦ Int.cast_nonneg (hc i hi))
      (fun i _ hi ↦ Int.cast_nonpos.2 (hc' i hi.le)) fun q _ ↦ hsum q, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by exact_mod_cast Int.ofNat_toNat (-c i)
  · have hpow (m : ℕ) (x : ι → 𝕃 k) : (p : 𝕎 k) ^ m • x = (p : 𝕃 k) ^ m • x := by
      rw [← algebraMap_smul (𝕃 k), map_pow, map_natCast]
    have hΦ' : wittFrobeniusMulVec r b k (e i) = (p : 𝕃 k) ^ c i • e (τ i) := by
      rw [← he, wittFrobeniusMulVec_self]
    have hexp : (p : 𝕃 k) ^ ((-c i).toNat + N) * (p : 𝕃 k) ^ c i = p ^ ((c i).toNat + N) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hu.ne_zero]
      congr 1
      lia
    have hcol (m : ℕ) (j : ι) : (p : 𝕎 k) ^ m • g.val.col j = (p : 𝕃 k) ^ (m + N) • e j := by
      rw [hg, hpow, smul_smul, pow_add]
    calc wittFrobeniusMulVec r b k ((p : 𝕎 k) ^ (-c i).toNat • g.val.col i)
      _ = (p : 𝕃 k) ^ ((-c i).toNat + N) • wittFrobeniusMulVec r b k (e i) := by
        rw [hcol, map_smulₛₗ, map_pow, map_natCast]
      _ = (p : 𝕎 k) ^ (c i).toNat • g.val.col (τ i) := by
        rw [hΦ', smul_smul, hexp, hcol]
  · simpa [Fin.forall_fin_two] using fun l ↦ hmem l i

/-- For a matrix `g` as in `exists_adapted_columns`, the map `x ↦ b σ(x) - x` sends the lattice
spanned by the `p ^ m' i • e i` onto the one spanned by the `e i`, over every algebraically closed
field. -/
private theorem surjOn_wittFrobeniusMulVec_sub_id_of_columns (hr : r ≠ 0) {g : GL ι (𝕃 k)}
    {τ : Equiv.Perm ι} {m m' : ι → ℕ} {s : Set ι} (hs : ∀ i, τ i ∈ s ↔ i ∈ s)
    (hm' : ∀ i ∈ s, m' i = 0) (hm : ∀ i ∉ s, m i = 0)
    (hg : ∀ i, wittFrobeniusMulVec r b k ((p : 𝕎 k) ^ m' i • g.val.col i) =
      (p : 𝕎 k) ^ m i • g.val.col (τ i)) (hu : IsUnit (algebraMap (𝕎 k) (𝕃 k) p))
    (K : Type*) [Field K] [IsAlgClosed K] [CharP K p] [Algebra k K] :
    Set.SurjOn (fun x ↦ wittFrobeniusMulVec r b K x - x)
      ((g • ProjectiveLattice.diagonal (fun i ↦ (m' i : ℤ)) hu).awayNatCastBaseChange
        (WittVector.map (algebraMap k K)))
      ((g • standard (𝕎 k) (𝕃 k) ι).awayNatCastBaseChange (WittVector.map (algebraMap k K))) := by
  let j := (Localization.awayNatCastMap p (WittVector.map (p := p) (algebraMap k K))).compLeft ι
  have hcol (m : ℕ) (i : ι) :
      (p : 𝕎 K) ^ m • (wittMapGL K g).val.col i = j ((p : 𝕎 k) ^ m • g.val.col i) := by
    rw [← Nat.cast_pow, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]
    congr 1
    ext l
    simp [j]
  have hgK (i : ι) : wittFrobeniusMulVec r b K ((p : 𝕎 K) ^ m' i • (wittMapGL K g).val.col i) =
      (p : 𝕎 K) ^ m i • (wittMapGL K g).val.col (τ i) := by
    rw [hcol, hcol, ← hg]
    simpa only [Algebra.toRingHom_ofId] using
      (compLeft_wittFrobeniusMulVec (Algebra.ofId k K) r b _).symm
  have key := LinearMap.surjOn_sub_id_span_of_apply_eq_smul (p := p) (IsNoetherian.noetherian _) hr
    (WittVector.residue_frobenius_pow r)
    (by rw [RingHom.coe_pow]; exact (WittVector.frobenius_bijective p K).iterate r)
    ((wittFrobeniusMulVec r b K).restrictScalarsₛₗ (Localization.awayNatCastMap_algebraMap p _))
    (e := (wittMapGL K g).val.col)
    (c := fun i ↦ (p : 𝕎 K) ^ m i) (c' := fun i ↦ (p : 𝕎 K) ^ m' i) τ hs
    (fun i ↦ (LinearMap.restrictScalarsₛₗ_apply _ _ _).trans (hgK i))
    (fun i hi ↦ by rw [hm' i hi, pow_zero]) (fun i hi ↦ by rw [hm i hi, pow_zero])
  rw [LinearMap.coe_restrictScalarsₛₗ] at key
  rw [awayNatCastBaseChange_GL_smul_standard,
    awayNatCastBaseChange_GL_smul_diagonal _ _ _ (IsLocalization.Away.algebraMap_isUnit _),
    ← coe_toSubmodule, ← coe_toSubmodule, toSubmodule_GL_smul_diagonal_natCast,
    GeneralLinearGroup.toSubmodule_smul_standard_eq_coefficientLattice,
    ← GeneralLinearGroup.span_range_col_eq_coefficientLattice]
  exact key

/-- Let `x ↦ b σ(x)` have the Newton slopes `ν`. Any two lattices `Λ` and `Λ'` contain lattices `Λ₀`
and `Λ₀'` such that `x ↦ b σ(x) - x` maps `Λ₀'` onto `Λ₀` over every algebraically closed field, and
the length of `Λ₀ ⧸ Λ₀'` is the sum of the negative parts of the slopes. -/
private theorem exists_adapted_lattices [IsAlgClosed k] [CharP k p] (hr : r ≠ 0) {ν : ι → ℚ}
    (hν : letI := IsFractionRing.toField (𝕎 k) (K := 𝕃 k)
      (b.val.mulVecSemilinear (Localization.awayNatCastMap p
        ((WittVector.frobenius : 𝕎 k →+* 𝕎 k) ^ r))).HasNewtonSlopes (p : 𝕃 k) ν)
    (Λ Λ' : ProjectiveLattice (𝕎 k) (𝕃 k) (ι → 𝕃 k)) :
    ∃ (Λ₀ Λ₀' : ProjectiveLattice (𝕎 k) (𝕃 k) (ι → 𝕃 k)) (d : ℕ),
      (d : ℚ) = ∑ i, max (-ν i) 0 ∧ Λ₀ ≤ Λ ∧ Λ₀' ≤ Λ' ∧ Λ₀' ≤ Λ₀ ∧
      wittFrobeniusTwist r b Λ₀' ≤ Λ₀ ∧ Module.length (𝕎 k) (RelQuotient Λ₀ Λ₀') = d ∧
      ∀ (K : Type w) [Field K] [IsAlgClosed K] [CharP K p] [Algebra k K],
        Set.SurjOn (fun x ↦ wittFrobeniusMulVec r b K x - x)
          (Λ₀'.awayNatCastBaseChange (WittVector.map (algebraMap k K)))
          (Λ₀.awayNatCastBaseChange (WittVector.map (algebraMap k K))) := by
  obtain ⟨g, τ, m, m', s, hs, hm', hm, hsum, hg, hmem⟩ := exists_adapted_columns hr hν Λ Λ'
  have hp : Irreducible (p : 𝕎 k) := WittVector.irreducible p
  have hu : IsUnit (algebraMap (𝕎 k) (𝕃 k) p) := IsLocalization.Away.algebraMap_isUnit _
  have hspan := toSubmodule_GL_smul_diagonal_natCast g m' hu
  have hspan₀ := (GeneralLinearGroup.toSubmodule_smul_standard_eq_coefficientLattice g).trans
    (GeneralLinearGroup.span_range_col_eq_coefficientLattice (R := 𝕎 k) g).symm
  have hrel : HasRelativePosition hu (fun i ↦ (m' i : ℤ)) (g • standard (𝕎 k) (𝕃 k) ι)
      (g • ProjectiveLattice.diagonal (fun i ↦ (m' i : ℤ)) hu) :=
    hasRelativePosition_iff.2 ⟨g, rfl, rfl⟩
  refine ⟨g • standard (𝕎 k) (𝕃 k) ι, g • ProjectiveLattice.diagonal (fun i ↦ (m' i : ℤ)) hu,
    ∑ i, m' i, hsum, ?_, ?_, (hrel.ge_iff_nonneg hp.not_isUnit).2 fun _ ↦ Int.natCast_nonneg _, ?_,
    hrel.length_relQuotient hp, fun K _ _ _ _ ↦ ?_⟩
  · rw [← toSubmodule_le_toSubmodule, hspan₀, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (hmem i).1
  · rw [← toSubmodule_le_toSubmodule, hspan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Λ'.toSubmodule.smul_mem _ (hmem i).2
  · rw [wittFrobeniusTwist_le_iff]
    intro x hx
    rw [← mem_toSubmodule, hspan] at hx
    have hle : Submodule.span (𝕎 k) (Set.range fun i ↦ (p : 𝕎 k) ^ m' i • g.val.col i) ≤
        (g • standard (𝕎 k) (𝕃 k) ι).toSubmodule.comap
          ((wittFrobeniusMulVec r b k).restrictScalarsₛₗ
            (Localization.awayNatCastMap_algebraMap p _)) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.restrictScalarsₛₗ_apply, hg, hspan₀]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    have := hle hx
    rwa [Submodule.mem_comap, LinearMap.restrictScalarsₛₗ_apply] at this
  · exact surjOn_wittFrobeniusMulVec_sub_id_of_columns hr hs hm' hm hg hu K

/-! ### The dimension formula -/

/-- **The dimension of preimages under the twisted Lang map.** Let `k` be algebraically closed of
characteristic `p`, let `σ = φ ^ r` with `r ≠ 0`, and let `x ↦ b σ(x)` have the Newton slopes `ν i`.
Let `Λ' ≤ Λ` be lattices with `b σ(Λ') ≤ Λ`. For a subfunctor `Y` of `S ↦ (𝕃 S)^ι ⧸ Λ_S` whose
inclusion is a fieldwise embedding, the preimage of `Y` under `x ↦ b σ(x) - x` in the quotient by
`Λ'` has dimension `dim Y + length (Λ ⧸ Λ') - d`, where `d = ∑ i, max (-ν i) 0`. Relative to the
same lattice the dimensions of the preimage and of `Y` differ by `-d = ∑ i, min (ν i) 0`. -/
theorem dimension_preimage_wittLangMap_add [IsAlgClosed k] [CharP k p] (hr : r ≠ 0) (h : Λ' ≤ Λ)
    (hb : wittFrobeniusTwist r b Λ' ≤ Λ) {ν : ι → ℚ}
    (hν : letI := IsFractionRing.toField (𝕎 k) (K := 𝕃 k)
      (b.val.mulVecSemilinear (Localization.awayNatCastMap p
        ((WittVector.frobenius : 𝕎 k →+* 𝕎 k) ^ r))).HasNewtonSlopes (p : 𝕃 k) ν)
    {d : ℕ} (hd : (d : ℚ) = ∑ i, max (-ν i) 0)
    {Y : Subfunctor (wittLoopQuotientFunctor.{w} Λ)} (hY : IsFieldwiseEmbedding Y.ι) :
    dimension (Y.preimage (wittLangMap h hb)).toFunctor + d =
      dimension Y.toFunctor + (Module.length (𝕎 k) (RelQuotient Λ Λ') : ℕ∞) := by
  obtain ⟨Λ₀, Λ₀', d', hd', hΛ, hΛ', h₀, hb₀, hlen, hsurj⟩ :=
    exists_adapted_lattices.{w} hr hν Λ Λ'
  obtain rfl : d = d' := by exact_mod_cast hd.trans hd'.symm
  -- Compute the dimension of the preimage in the quotient by `Λ₀'` in two ways.
  have h₁ := dimension_preimage_wittLoopQuotientMap hΛ' (hY.preimage (wittLangMap h hb))
  have h₂ := dimension_preimage_wittLangMap_of_surjOn hr h₀ hb₀ hsurj
    (hY.preimage (wittLoopQuotientMap hΛ))
  rw [dimension_preimage_wittLoopQuotientMap hΛ hY, ← Subfunctor.preimage_comp,
    ← wittLoopQuotientMap_comp_wittLangMap h hb h₀ hb₀ hΛ hΛ', Subfunctor.preimage_comp, h₁] at h₂
  have h₃ := length_relQuotient_eq_add h₀ hΛ
  rw [length_relQuotient_eq_add hΛ' h, hlen] at h₃
  have hfin : Module.length (𝕎 k) (RelQuotient Λ' Λ₀') ≠ ⊤ :=
    Module.length_ne_top_iff.2 (isFiniteLength_relQuotient (.powers (p : 𝕎 k)) Λ' Λ₀')
  generalize Module.length (𝕎 k) (RelQuotient Λ' Λ₀') = a at h₂ h₃ hfin
  generalize Module.length (𝕎 k) (RelQuotient Λ Λ₀) = c at h₂ h₃
  generalize Module.length (𝕎 k) (RelQuotient Λ Λ') = e at h₃ ⊢
  generalize dimension (Y.preimage (wittLangMap h hb)).toFunctor = x at h₂ ⊢
  generalize dimension Y.toFunctor = y at h₂ ⊢
  lift a to ℕ using hfin
  rw [← ENat.WithBot.add_natCast_cancel (c := a)]
  have h₃ : (a + e : WithBot ℕ∞) = d + c := by exact_mod_cast h₃
  calc x + d + a = (x + a) + d := add_right_comm _ _ _
    _ = y + (c + d) := by rw [← add_assoc, ← h₂]; norm_cast
    _ = y + (a + e) := by rw [h₃, add_comm (d : WithBot ℕ∞)]
    _ = y + e + a := by rw [add_comm (a : WithBot ℕ∞), add_assoc]

end Field

/-! ### Maximal parabolics -/

section MaximalParabolic

open scoped Kronecker in
/-- The map `X ↦ A σ(X) D⁻¹` on matrices is `x ↦ b σ(x)` on the vectors of their entries, for
`b = (D⁻¹)ᵀ ⊗ A`. -/
theorem wittFrobeniusMulVec_inverseTranspose_kronecker_vec {k : Type u} [CommRing k] {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (r : ℕ) (A : GL m (𝕃 k))
    (D : GL n (𝕃 k)) (S : Type*) [CommRing S] [Algebra k S] (X : Matrix m n (𝕃 S)) :
    wittFrobeniusMulVec r
        (GeneralLinearGroup.kroneckerHom (GeneralLinearGroup.inverseTranspose D, A)) S (vec X) =
      vec ((wittMapGL S A).val * X.map (Localization.awayNatCastMap p
        ((WittVector.frobenius : 𝕎 S →+* 𝕎 S) ^ r)) * ((wittMapGL S D)⁻¹).val) := by
  have h : (wittMapGL S (GeneralLinearGroup.kroneckerHom (GeneralLinearGroup.inverseTranspose D, A))
      ).val = ((wittMapGL S D)⁻¹).valᵀ ⊗ₖ (wittMapGL S A).val := by
    simp only [wittMapGL_def, GeneralLinearGroup.map_kroneckerHom,
      GeneralLinearGroup.map_inverseTranspose, GeneralLinearGroup.coe_kroneckerHom,
      GeneralLinearGroup.coe_inverseTranspose]
  rw [wittFrobeniusMulVec_def, h, kronecker_mulVecSemilinear_vec, transpose_transpose]

variable {m n : Type v} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **The dimension formula for the unipotent radical of a maximal parabolic.** Let `x ↦ A σ(x)`
have the Newton slopes `ν i` and let `x ↦ D σ(x)` have the Newton slopes `μ j`. Identify a matrix
`X` with the vector `vec X` of its entries, indexed by `n × m`. Then `X ↦ A σ(X) D⁻¹` is the map
`x ↦ b σ(x)` for `b = (D⁻¹)ᵀ ⊗ A`
(`TauCeti.ADLV.wittFrobeniusMulVec_inverseTranspose_kronecker_vec`). The slopes of the
isocrystal `X ↦ A σ(X) D⁻¹` on the unipotent radical are the pairings `ν i - μ j` of its roots with
the Newton point of `diag(A, D)`. So the preimages under `X ↦ A σ(X) D⁻¹ - X` have the dimension of
`TauCeti.ADLV.dimension_preimage_wittLangMap_add` with `d = ∑ i, ∑ j, max (μ j - ν i) 0`. -/
theorem dimension_preimage_wittLangMap_inverseTranspose_kronecker_add [Field k] [IsAlgClosed k]
    [CharP k p] {r : ℕ} (hr : r ≠ 0) {A : GL m (𝕃 k)} {D : GL n (𝕃 k)}
    {Λ Λ' : ProjectiveLattice (𝕎 k) (𝕃 k) (n × m → 𝕃 k)} (h : Λ' ≤ Λ)
    (hb : wittFrobeniusTwist r
      (GeneralLinearGroup.kroneckerHom (GeneralLinearGroup.inverseTranspose D, A)) Λ' ≤ Λ)
    {ν : m → ℚ} {μ : n → ℚ}
    (hA : letI := IsFractionRing.toField (𝕎 k) (K := 𝕃 k)
      (A.val.mulVecSemilinear (Localization.awayNatCastMap p
        ((WittVector.frobenius : 𝕎 k →+* 𝕎 k) ^ r))).HasNewtonSlopes (p : 𝕃 k) ν)
    (hD : letI := IsFractionRing.toField (𝕎 k) (K := 𝕃 k)
      (D.val.mulVecSemilinear (Localization.awayNatCastMap p
        ((WittVector.frobenius : 𝕎 k →+* 𝕎 k) ^ r))).HasNewtonSlopes (p : 𝕃 k) μ)
    {d : ℕ} (hd : (d : ℚ) = ∑ i, ∑ j, max (μ j - ν i) 0)
    {Y : Subfunctor (wittLoopQuotientFunctor.{w} Λ)} (hY : IsFieldwiseEmbedding Y.ι) :
    dimension (Y.preimage (wittLangMap h hb)).toFunctor + d =
      dimension Y.toFunctor + (Module.length (𝕎 k) (RelQuotient Λ Λ') : ℕ∞) := by
  let := IsFractionRing.toField (𝕎 k) (K := 𝕃 k)
  have hν := hD.mulVecSemilinear_transpose_inv_kronecker (WittVector.natCast_p_away_ne_zero p k)
    (map_natCast _ p) hA
  refine dimension_preimage_wittLangMap_add hr h hb (ν := fun q ↦ ν q.2 - μ q.1) ?_ ?_ hY
  · rwa [GeneralLinearGroup.coe_kroneckerHom, GeneralLinearGroup.coe_inverseTranspose]
  · rw [hd, Fintype.sum_prod_type_right]
    simp only [neg_sub]

end MaximalParabolic

end TauCeti.ADLV
