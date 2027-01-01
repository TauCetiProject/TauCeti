/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.LocallyConstant.Algebra
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Perfect
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.SchubertBound
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Connected
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.Degree
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.IwahoriChain.Basic
public import TauCeti.RingTheory.Spectrum.Prime.LocallyConstant.Basic
public import TauCeti.RingTheory.Spectrum.Prime.LocallyConstant.FilteredColimit
import TauCeti.Algebra.CharP.Frobenius.Basic
import TauCeti.CategoryTheory.Subfunctor.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.RingTheory.Perfect.PerfectClosure
import TauCeti.RingTheory.Spectrum.Prime.RingHom
import TauCeti.RingTheory.WittVector.FractionRing
import TauCeti.RingTheory.WittVector.MapEquiv
import TauCeti.RingTheory.WittVector.Teichmuller.Basic
import TauCeti.RingTheory.Idempotents.Combination
import TauCeti.RingTheory.Length.Subquotient
import Mathlib.Data.ENat.BigOperators

/-!
# The degree of a Witt vector lattice

Let `p` be a prime and `A` a reduced ring with `p = 0`. To a lattice `Λ` in `W(A)[1/p]ⁿ`, a point of
the functor of Witt vector lattices of `GL_n` (`TauCeti.AffineGrassmannian.wittLatticeFunctor`),
this file attaches its degree `TauCeti.AffineGrassmannian.wittDegree Λ`, a locally constant function
`Spec A → ℤ`. At a point `x` it is the degree of the base change of `Λ` to `W(K)`, that is, the
length of `W(K)ⁿ ⧸ (Λ_K ∩ W(K)ⁿ)` minus that of `Λ_K ⧸ (Λ_K ∩ W(K)ⁿ)`, for any perfect field `K`
over the residue field of `x`. For `Λ = g W(A)ⁿ` it is the `p`-adic valuation of `det g` at each
point.

The function is locally constant because both `{x | d ≤ degree Λ_x}` and `{x | degree Λ_x ≤ d}` are
closed. If `p ^ m W(A)ⁿ ⊆ Λ ⊆ p ^ (-m) W(A)ⁿ`, these are conditions that the quotients
`p ^ (-m) W(A)ⁿ ⧸ Λ` and `Λ ⧸ p ^ m W(A)ⁿ` have large length at `x`, and Fitting ideals cut out such
loci (`TauCeti.wittTypeLeIdeal_unit_le_ker_iff`).

The degree is compatible with base change, so it is a natural transformation from the lattice
functor to the functor `A ↦ LocallyConstant (Spec A) ℤ` represented by the discrete space `ℤ`, and
it cuts the lattice functor into open and closed pieces of constant degree. The bounded piece
`Gr_{≤μ}` lies in the piece of degree `∑ i, μ i`. On perfect `k`-algebras, for `n ≥ 1` and a base
ring `k` such that the locus `p = 0` in `Spec k` is connected, the pieces of constant degree are
connected; this is proved in `TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Components`.

In rank one, over a perfect ring `A`, the degree is a bijection: the Witt vector affine Grassmannian
of the multiplicative group is the discrete space `ℤ`. Equivalently, sending a unit of `W(A)[1/p]`
to its order (`TauCeti.AffineGrassmannian.wittOrd`) gives a short exact sequence
`1 → W(A)ˣ → W(A)[1/p]ˣ → LocallyConstant (Spec A) ℤ → 0`. Only injectivity uses that `A` is
perfect, and it fails over other reduced rings: over `A = 𝔽_p(t)` the lattices `p W(A)` and
`V[t] W(A)`, where `V` is the Verschiebung, are different, but both have degree one.

## Main definitions

* `TauCeti.AffineGrassmannian.wittDegree`: the degree of a lattice, as a locally constant function
  on `Spec A`.
* `TauCeti.AffineGrassmannian.wittDegreeHom`: the degree as a natural transformation.
* `TauCeti.AffineGrassmannian.perfectAlgebraWittDegreeHom p n k`: the same natural transformation on
  perfect `k`-algebras.
* `TauCeti.AffineGrassmannian.wittDegreeSubfunctor p n d`: the lattices of constant degree `d`.
* `TauCeti.AffineGrassmannian.perfectAlgebraWittDegreeSubfunctor p n k d`: the same subfunctor on
  perfect `k`-algebras.
* `TauCeti.AffineGrassmannian.wittOrd`: the order homomorphism on the units of `W(A)[1/p]`.
* `TauCeti.AffineGrassmannian.perfectWittLatticeFunctorOneIso`: on perfect rings, the functor of
  lattices of rank one is isomorphic to `A ↦ LocallyConstant (Spec A) ℤ`.

## Main results

* `TauCeti.AffineGrassmannian.wittDegree_comap_bot`: the value of the degree at the point defined by
  a map to a perfect field.
* `TauCeti.AffineGrassmannian.wittDegree_awayNatCastBaseChange_frobenius`: the degree is invariant
  under the Frobenius.
* `TauCeti.AffineGrassmannian.wittDegree_GL_smul_eq_wittOrd_det_add`: the degree of `g • Λ` is
  `ord (det g) + degree Λ`.
* `TauCeti.AffineGrassmannian.eq_of_le_of_wittDegree_eq`: nested lattices of the same degree are
  equal.
* `TauCeti.AffineGrassmannian.exists_ideal_length_quotient_iInf_le_iff`: the colength in a lattice
  of its intersection with a family of others is semicontinuous, so its fibres are locally closed
  (`TauCeti.AffineGrassmannian.exists_isLocallyClosed_length_quotient_iInf_eq_iff`).
* `TauCeti.AffineGrassmannian.map_mem_wittDegreeSubfunctor_iff`: the lattices of degree `d` form an
  open and closed subfunctor.
* `TauCeti.AffineGrassmannian.mem_perfectAlgebraWittDegreeSubfunctor_field_iff`: over a perfect
  field `K`, the lattices of constant degree `d` are the lattices over `W(K)` of degree `d`.
* `TauCeti.AffineGrassmannian.schubertWittLatticeSubfunctor_le_wittDegreeSubfunctor`: the lattices
  in `Gr_{≤μ}` have degree `∑ i, μ i`.
* `TauCeti.AffineGrassmannian.wittOrd_surjective`, `TauCeti.AffineGrassmannian.ker_wittOrd`: the
  short exact sequence above.
* `TauCeti.AffineGrassmannian.wittDegree_surjective`: for `n ≥ 1` every locally constant integer
  valued function is the degree of a lattice.
* `TauCeti.AffineGrassmannian.wittDegree_bijective_fin_one`: the classification of lattices of rank
  one over a perfect ring.

## References

* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math. 185
  (2017), §1.
* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §§7–8.
-/

public section

open CategoryTheory IsLocalRing Matrix Module
open scoped TensorProduct

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

universe u v

variable {p : ℕ} [Fact p.Prime]

local notation "𝕎" => WittVector p

section Semicontinuity

variable {A : Type*} [CommRing A] {K : Type*} [Field K] [CharP K p] [PerfectRing K p]

/-- **The degree jumps on closed sets.** For Witt vector lattices `Λ ⊆ Λ'` over `A` and a ring map
`ψ` from `A` to a perfect field `K` of characteristic `p`, the degrees of the base changes of `Λ`
and `Λ'` along `W(ψ)` differ by at least `N` exactly when `ψ` kills the ideal
`TauCeti.wittTypeLeIdeal` of `Λ' ⧸ Λ` for the one-element family `N`. -/
theorem wittTypeLeIdeal_relQuotient_le_ker_iff {ι : Type*} [Finite ι]
    {Λ Λ' : ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A))
      (ι → Localization.Away (p : 𝕎 A))} (h : Λ ≤ Λ') (ψ : A →+* K) (N : ℕ) :
    wittTypeLeIdeal p A (RelQuotient Λ' Λ) (fun _ : Unit ↦ N) ≤ RingHom.ker ψ ↔
      (N : ℤ) ≤ (Λ.awayNatCastBaseChange (WittVector.map ψ)).degree -
        (Λ'.awayNatCastBaseChange (WittVector.map ψ)).degree := by
  let := (WittVector.map (p := p) ψ).toAlgebra
  rw [wittTypeLeIdeal_unit_le_ker_iff ψ (RingHom.algebraMap_toAlgebra _),
    (relQuotientAwayNatCastBaseChangeEquiv (WittVector.map ψ) h).length_eq,
    ← length_relQuotient_eq_degree_sub (Submonoid.powers (p : 𝕎 K))
      (awayNatCastBaseChange_mono (WittVector.map ψ) h), Nat.cast_le,
    ← ENat.natCast_le_natCast, ENat.natCast_toNat (length_ne_top_iff.mpr
      (isFiniteLength_relQuotient (Submonoid.powers (p : 𝕎 K)) _ _))]

variable [FaithfulSMul (WittVector p A) (Localization.Away (p : WittVector p A))]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Λ : ProjectiveLattice (WittVector p A) (Localization.Away (p : WittVector p A))
    (ι → Localization.Away (p : WittVector p A))} {m : ℕ}

/-- The degree of the base change of a constant diagonal lattice. -/
private theorem degree_awayNatCastBaseChange_diagonal_const (k : ℤ) (ψ : A →+* K) :
    (ProjectiveLattice.awayNatCastBaseChange (WittVector.map ψ) (diagonal (fun _ : ι ↦ k)
      (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 A))
        (p : 𝕎 A)))).degree = Fintype.card ι * k := by
  rw [awayNatCastBaseChange_diagonal _ _ _ (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)),
    degree_diagonal (WittVector.irreducible p)]
  simp

/-- **Lower bounds on the degree are closed conditions.** -/
private theorem le_degree_iff (hm : Λ.IsBoundedBy (p ^ m : 𝕎 A)) (ψ : A →+* K) (d : ℤ) :
    d ≤ (Λ.awayNatCastBaseChange (WittVector.map ψ)).degree ↔
      wittTypeLeIdeal p A
        (RelQuotient (diagonal (fun _ ↦ -(m : ℤ))
          (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 A))) Λ)
          (fun _ : Unit ↦ (d + Fintype.card ι * m).toNat) ≤ RingHom.ker ψ := by
  have h := ((isBoundedBy_pow_iff_diagonal m
    (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 A))).mp hm).2
  have h0 := (wittTypeLeIdeal_relQuotient_le_ker_iff h ψ 0).mp (by simp [wittTypeLeIdeal_le_iff])
  rw [wittTypeLeIdeal_relQuotient_le_ker_iff h]
  rw [degree_awayNatCastBaseChange_diagonal_const] at h0 ⊢
  lia

/-- **Upper bounds on the degree are closed conditions.** -/
private theorem degree_le_iff (hm : Λ.IsBoundedBy (p ^ m : 𝕎 A)) (ψ : A →+* K) (d : ℤ) :
    (Λ.awayNatCastBaseChange (WittVector.map ψ)).degree ≤ d ↔
      wittTypeLeIdeal p A
        (RelQuotient Λ (diagonal (fun _ ↦ (m : ℤ))
          (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 A))))
          (fun _ : Unit ↦ (Fintype.card ι * m - d).toNat) ≤ RingHom.ker ψ := by
  have h := ((isBoundedBy_pow_iff_diagonal m
    (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 A))).mp hm).1
  have h0 := (wittTypeLeIdeal_relQuotient_le_ker_iff h ψ 0).mp (by simp [wittTypeLeIdeal_le_iff])
  rw [wittTypeLeIdeal_relQuotient_le_ker_iff h]
  rw [degree_awayNatCastBaseChange_diagonal_const] at h0 ⊢
  lia

omit [FaithfulSMul (WittVector p A) (Localization.Away (p : WittVector p A))] in
/-- Let `F` and `Λ i` be lattices contained in `L`. At a point, `F ⧸ (F ∩ ⋂ i, Λ i)` has length at
most `k` exactly when the cokernel of `F → ∏ i, L ⧸ Λ i` has length at least
`∑ i, length (L ⧸ Λ i) - k`. -/
private theorem length_quotient_iInf_le_iff_wittTypeLeIdeal {ι : Type*} [Finite ι] {κ : Type*}
    [Fintype κ]
    {F L : ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A)) (ι → Localization.Away (p : 𝕎 A))}
    {Λ : κ → ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A))
      (ι → Localization.Away (p : 𝕎 A))} (hF : F ≤ L) (hΛ : ∀ i, Λ i ≤ L) (φ : A →+* K) (k : ℕ) :
    Module.length (𝕎 K) ((F.awayNatCastBaseChange (WittVector.map φ)).toSubmodule ⧸
        (⨅ i, ((Λ i).awayNatCastBaseChange (WittVector.map φ)).toSubmodule).comap
          (F.awayNatCastBaseChange (WittVector.map φ)).toSubmodule.subtype) ≤ k ↔
      wittTypeLeIdeal p A ((∀ i, RelQuotient L (Λ i)) ⧸ LinearMap.range (toPiRelQuotient Λ hF))
        (fun _ : Unit ↦ (∑ i, (((Λ i).awayNatCastBaseChange (WittVector.map φ)).degree -
          (L.awayNatCastBaseChange (WittVector.map φ)).degree) - k).toNat) ≤ RingHom.ker φ := by
  let := (WittVector.map (p := p) φ).toAlgebra
  rw [wittTypeLeIdeal_unit_le_ker_iff φ (RingHom.algebraMap_toAlgebra _),
    (quotientRangeToPiRelQuotientAwayNatCastBaseChangeEquiv
      (WittVector.map (p := p) φ) hF hΛ).length_eq]
  have hadd := length_quotient_iInf_add_length_quotient_range_toPiRelQuotient
    (fun i ↦ (Λ i).awayNatCastBaseChange (WittVector.map φ))
    (awayNatCastBaseChange_mono (WittVector.map φ) hF)
  have hfin (i : κ) := Module.length_ne_top_iff.mpr
    (isFiniteLength_relQuotient (Submonoid.powers (p : 𝕎 K))
      (L.awayNatCastBaseChange (WittVector.map φ)) ((Λ i).awayNatCastBaseChange (WittVector.map φ)))
  have hD : ∑ i, (((Λ i).awayNatCastBaseChange (WittVector.map φ)).degree -
      (L.awayNatCastBaseChange (WittVector.map φ)).degree) = ((∑ i, Module.length (𝕎 K) (RelQuotient
        (L.awayNatCastBaseChange (WittVector.map φ))
          ((Λ i).awayNatCastBaseChange (WittVector.map φ)))).toNat : ℤ) := by
    rw [ENat.toNat_sum fun i _ ↦ hfin i, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (length_relQuotient_eq_degree_sub
      (Submonoid.powers (p : 𝕎 K)) (awayNatCastBaseChange_mono _ (hΛ i))).symm
  have hq := WithTop.add_ne_top.mp
    (hadd.trans_ne (ENat.sum_ne_top.mpr fun i (_ : i ∈ Finset.univ) ↦ hfin i))
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp hq.1
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp hq.2
  rw [hD, ← hadd, ← ha]
  rw [← hc, ← Nat.cast_add, ENat.toNat_natCast, Nat.cast_le, Nat.cast_le]
  omega

omit [FaithfulSMul (WittVector p A) (Localization.Away (p : WittVector p A))] in
/-- **The degree at a point.** The degree of the base change of a Witt vector lattice over `A` along
a map from `A` to a perfect field of characteristic `p` depends only on the kernel of the map, that
is, on the point of `Spec A` that it defines. -/
theorem degree_awayNatCastBaseChange_eq_of_ker_eq {ι : Type*} [Finite ι]
    {Λ : ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A)) (ι → Localization.Away (p : 𝕎 A))}
    {K' : Type*} [Field K'] [CharP K' p] [PerfectRing K' p] (ψ : A →+* K) (ψ' : A →+* K')
    (h : RingHom.ker ψ = RingHom.ker ψ') :
    (Λ.awayNatCastBaseChange (WittVector.map ψ)).degree =
      (Λ.awayNatCastBaseChange (WittVector.map ψ')).degree := by
  classical
  let := Fintype.ofFinite ι
  -- Both maps factor through the domain `A ⧸ ker ψ`, over which the standard lattice is available.
  have := RingHom.ker_isPrime ψ
  let π := Ideal.Quotient.mk (RingHom.ker ψ)
  let φ := Ideal.Quotient.lift (RingHom.ker ψ) ψ fun _ ha ↦ ha
  let φ' := Ideal.Quotient.lift (RingHom.ker ψ) ψ' fun _ ha ↦ h.le ha
  have hφ : φ.comp π = ψ := Ideal.Quotient.lift_comp_mk _ _ _
  have hφ' : φ'.comp π = ψ' := Ideal.Quotient.lift_comp_mk _ _ _
  have hker : RingHom.ker φ = RingHom.ker φ' :=
    Ideal.comap_injective_of_surjective π Ideal.Quotient.mk_surjective <| by
      rw [RingHom.comap_ker, RingHom.comap_ker, hφ, hφ', h]
  rw [← hφ, ← hφ', WittVector.map_comp, WittVector.map_comp, awayNatCastBaseChange_comp,
    awayNatCastBaseChange_comp]
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := exists_isBoundedBy
    (Submonoid.powers (p : 𝕎 (A ⧸ RingHom.ker ψ))) (Λ.awayNatCastBaseChange (WittVector.map π))
  refine eq_of_forall_le_iff fun d ↦ ?_
  rw [le_degree_iff hm, le_degree_iff hm, hker]

end Semicontinuity

variable {n : ℕ} {A A' : (isReducedFpAlgebra.{u} p).FullSubcategory}

private theorem exists_locallyConstant_degree (Λ : (wittLatticeFunctor p n).obj A) :
    ∃ d : LocallyConstant (PrimeSpectrum A.obj) ℤ,
      ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A.obj →+* K),
        d (PrimeSpectrum.comap φ ⊥) = (Λ.awayNatCastBaseChange (WittVector.map φ)).degree := by
  choose K _ _ _ ψ hψ using fun x : PrimeSpectrum A.obj ↦
    x.asIdeal.exists_ringHom_perfectField_ker_eq (isReducedFpAlgebra_iff.mp A.property).2
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := exists_isBoundedBy (Submonoid.powers (p : 𝕎 A.obj)) Λ
  let d (x : PrimeSpectrum A.obj) : ℤ := (Λ.awayNatCastBaseChange (WittVector.map (ψ x))).degree
  have hle (c : ℤ) : IsClosed {x | d x ≤ c} := by
    simp_rw [d, degree_le_iff hm, hψ]
    exact PrimeSpectrum.isClosed_zeroLocus _
  have hge (c : ℤ) : IsClosed {x | c ≤ d x} := by
    simp_rw [d, le_degree_iff hm, hψ]
    exact PrimeSpectrum.isClosed_zeroLocus _
  refine ⟨⟨d, IsLocallyConstant.iff_isOpen_fiber.mpr fun c ↦ ?_⟩, fun L _ _ _ φ ↦
    degree_awayNatCastBaseChange_eq_of_ker_eq _ _ (hψ _)⟩
  convert ((hle (c - 1)).union (hge (c + 1))).isOpen_compl using 1
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_union,
    Set.mem_ofPred_eq]
  lia

/-- **The degree of a Witt vector lattice.** For a lattice `Λ` in `W(A)[1/p]ⁿ` over a reduced ring
`A` with `p = 0`, the locally constant function on `Spec A` whose value at a point `x` is the degree
(`TauCeti.ProjectiveLattice.degree`) of the base change of `Λ` to `W(K)`, for any perfect field `K`
over the residue field of `x` (`TauCeti.AffineGrassmannian.wittDegree_comap_bot`). For
`Λ = g W(A)ⁿ` it is the valuation of the determinant of `g`
(`TauCeti.AffineGrassmannian.wittDegree_GL_smul_eq_wittOrd_det_add`). -/
noncomputable def wittDegree (Λ : (wittLatticeFunctor p n).obj A) :
    LocallyConstant (PrimeSpectrum A.obj) ℤ :=
  (exists_locallyConstant_degree Λ).choose

/-- The value of the degree of `Λ` at the point of `Spec A` defined by a map `φ : A → K` to a
perfect field of characteristic `p` is the degree of the base change of `Λ` along `W(φ)`. -/
@[simp]
theorem wittDegree_comap_bot (Λ : (wittLatticeFunctor p n).obj A) {K : Type v} [Field K] [CharP K p]
    [PerfectRing K p] (φ : A.obj →+* K) :
    wittDegree Λ (PrimeSpectrum.comap φ ⊥) =
      (Λ.awayNatCastBaseChange (WittVector.map φ)).degree := by
  obtain ⟨L, _, _, _, ψ, hψ⟩ := (PrimeSpectrum.comap φ ⊥).exists_ringHom_perfectField_comap_bot_eq
    (isReducedFpAlgebra_iff.mp A.property).2
  rw [← hψ, wittDegree, (exists_locallyConstant_degree Λ).choose_spec ψ,
    degree_awayNatCastBaseChange_eq_of_ker_eq ψ φ (congrArg PrimeSpectrum.asIdeal hψ)]

/-- The degree of `Λ` is the only locally constant function whose value at each map to a perfect
field is the degree of the base change of `Λ`. -/
theorem wittDegree_eq_iff {Λ : (wittLatticeFunctor p n).obj A}
    {d : LocallyConstant (PrimeSpectrum A.obj) ℤ} :
    wittDegree Λ = d ↔ ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A.obj →+* K),
      (Λ.awayNatCastBaseChange (WittVector.map φ)).degree = d (PrimeSpectrum.comap φ ⊥) := by
  refine ⟨?_, fun h ↦ LocallyConstant.coe_injective <|
    PrimeSpectrum.funext_of_forall_perfectField (isReducedFpAlgebra_iff.mp A.property).2
      fun K _ _ _ φ ↦ ?_⟩
  · rintro rfl K _ _ _ φ
    exact (wittDegree_comap_bot Λ φ).symm
  · rw [wittDegree_comap_bot, h φ]

/-- **The degree is compatible with base change.** -/
theorem wittDegree_map (f : A ⟶ A') (Λ : (wittLatticeFunctor p n).obj A) :
    wittDegree ((wittLatticeFunctor p n).map f Λ) =
      (wittDegree Λ).comap ⟨PrimeSpectrum.comap f.hom.hom, PrimeSpectrum.continuous_comap _⟩ :=
  wittDegree_eq_iff.mpr fun K _ _ _ φ ↦ by
    rw [wittLatticeFunctor_map_apply, ← awayNatCastBaseChange_comp, ← WittVector.map_comp,
      ← wittDegree_comap_bot, LocallyConstant.coe_comap_apply, ContinuousMap.coe_mk,
      PrimeSpectrum.comap_comp_apply]

/-- **The degree is invariant under the Frobenius.** The base change of a lattice along the
Frobenius of `W(A)` has the same degree, since the Frobenius of `A` is the identity on `Spec A`. -/
@[simp]
theorem wittDegree_awayNatCastBaseChange_frobenius (Λ : (wittLatticeFunctor p n).obj A) :
    wittDegree (Λ.awayNatCastBaseChange (WittVector.frobenius (p := p) (R := A.obj))) =
      wittDegree Λ := by
  rcases subsingleton_or_nontrivial A.obj with hA | hA
  · exact LocallyConstant.ext fun q ↦ isEmptyElim q
  have : CharP A.obj p :=
    (CharP.charP_iff_prime_eq_zero Fact.out).mpr (isReducedFpAlgebra_iff.mp A.property).2
  have hF := wittLatticeFunctor_map_apply
    (ObjectProperty.homMk (CommRingCat.ofHom (_root_.frobenius A.obj p)) : A ⟶ A) Λ
  rw [ObjectProperty.homMk_hom, CommRingCat.hom_ofHom] at hF
  rw [WittVector.frobenius_eq_map_frobenius, ← hF, wittDegree_map]
  refine LocallyConstant.ext fun q ↦ ?_
  rw [LocallyConstant.coe_comap_apply, ContinuousMap.coe_mk]
  exact congrArg (wittDegree Λ) (PrimeSpectrum.ext (q.isPrime.comap_frobenius p))

/-- Over a perfect field `k`, the degree of a lattice as a function on the one-point space `Spec k`
is its degree as a lattice over the discrete valuation ring `W(k)`. -/
theorem wittDegree_eq_const_degree {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
    (hk : isReducedFpAlgebra p (CommRingCat.of k))
    (Λ : (wittLatticeFunctor p n).obj ⟨CommRingCat.of k, hk⟩) :
    wittDegree Λ = LocallyConstant.const _ (ProjectiveLattice.degree (B := 𝕎 k) Λ) := by
  ext x
  rw [Subsingleton.elim (α := PrimeSpectrum k) x (PrimeSpectrum.comap (RingHom.id k) ⊥),
    wittDegree_comap_bot, WittVector.map_id, awayNatCastBaseChange_id, LocallyConstant.coe_const,
    Function.const_apply]

/-- The standard lattice has degree zero. -/
@[simp]
theorem wittDegree_standard :
    wittDegree (standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n)) = 0 :=
  wittDegree_eq_iff.mpr fun K _ _ _ φ ↦ by
    rw [awayNatCastBaseChange_standard, degree_standard, zero_apply]

/-- The lattice `diag(p^k) W(A)ⁿ` has constant degree `∑ i, k i`. -/
@[simp]
theorem wittDegree_diagonal (k : Fin n → ℤ)
    (hξ : IsUnit (algebraMap (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) p)) :
    wittDegree (diagonal k hξ) = LocallyConstant.const _ (∑ i, k i) :=
  wittDegree_eq_iff.mpr fun K _ _ _ φ ↦ by
    rw [awayNatCastBaseChange_diagonal _ _ _ (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)),
      degree_diagonal (WittVector.irreducible p), LocallyConstant.coe_const, Function.const_apply]

/-- The `i`-th lattice of the standard chain has constant degree `n - 1 - i`, the number of indices
after `i`. -/
@[simp]
theorem wittDegree_standardChain (i : Fin n)
    (hξ : IsUnit (algebraMap (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) p)) :
    wittDegree (standardChain hξ i) = LocallyConstant.const _ (i.rev : ℤ) := by
  rw [standardChain_def, wittDegree_diagonal, Finset.sum_boole, Finset.filter_lt_eq_Ioi,
    Fin.card_Ioi, Fin.val_rev]
  congr 2
  omega

/-- **Nested lattices of the same degree are equal**, over every coefficient ring, perfect or
not. -/
theorem eq_of_le_of_wittDegree_eq {Λ Λ' : (wittLatticeFunctor p n).obj A} (h : Λ ≤ Λ')
    (hd : wittDegree Λ = wittDegree Λ') : Λ = Λ' :=
  eq_of_le_of_forall_perfectField h fun K _ _ _ φ ↦
    (awayNatCastBaseChange_mono _ h).eq_of_not_lt fun hlt ↦
      (degree_strictAnti (Submonoid.powers (p : 𝕎 K)) hlt).ne' <| by
        rw [← wittDegree_comap_bot, ← wittDegree_comap_bot, hd]

/-- The degree is decreasing: at every point, a smaller lattice has degree at least that of a larger
one. -/
theorem wittDegree_antitone (x : PrimeSpectrum A.obj) :
    Antitone fun Λ : (wittLatticeFunctor p n).obj A ↦ wittDegree Λ x := by
  intro Λ Λ' h
  dsimp only
  obtain ⟨K, _, _, _, φ, rfl⟩ := x.exists_ringHom_perfectField_comap_bot_eq
    (isReducedFpAlgebra_iff.mp A.property).2
  rw [wittDegree_comap_bot, wittDegree_comap_bot]
  exact (degree_strictAnti (Submonoid.powers (p : 𝕎 K))).antitone (awayNatCastBaseChange_mono _ h)

/-- The degree of a translate `g • Λ` is that of `Λ` shifted by the degree of `g • W(A)ⁿ`. -/
theorem wittDegree_GL_smul (g : GL (Fin n) (Localization.Away (p : 𝕎 A.obj)))
    (Λ : (wittLatticeFunctor p n).obj A) :
    wittDegree (g • Λ) =
      wittDegree (g • standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n)) +
        wittDegree Λ :=
  wittDegree_eq_iff.mpr fun K _ _ _ φ ↦ by
    rw [add_apply, wittDegree_comap_bot, wittDegree_comap_bot, awayNatCastBaseChange_GL_smul,
      awayNatCastBaseChange_GL_smul, awayNatCastBaseChange_standard,
      degree_GL_smul (Submonoid.powers (p : 𝕎 K))]

/-- The case of finitely many lattices `Λ i` of
`TauCeti.AffineGrassmannian.exists_ideal_length_quotient_iInf_le_iff`. -/
private theorem exists_ideal_length_quotient_iInf_le_iff_of_finite {κ : Type*} [Finite κ]
    (F : (wittLatticeFunctor p n).obj A) (Λ : κ → (wittLatticeFunctor p n).obj A) (k : ℕ) :
    ∃ I : Ideal A.obj, ∀ ⦃K : Type v⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A.obj →+* K),
      I ≤ RingHom.ker φ ↔
        Module.length (𝕎 K) ((F.awayNatCastBaseChange (WittVector.map φ)).toSubmodule ⧸
          (⨅ i, ((Λ i).awayNatCastBaseChange (WittVector.map φ)).toSubmodule).comap
            (F.awayNatCastBaseChange (WittVector.map φ)).toSubmodule.subtype) ≤ k := by
  classical
  let := Fintype.ofFinite κ
  -- A lattice `L` containing `F` and all `Λ i`.
  obtain ⟨N, hN⟩ := exists_forall_le_diagonal_const_neg (IsLocalization.Away.algebraMap_isUnit
    (S := Localization.Away (p : 𝕎 A.obj)) (p : 𝕎 A.obj)) (fun i : Option κ ↦ i.elim F Λ)
  set L : (wittLatticeFunctor p n).obj A := diagonal (fun _ ↦ -(N : ℤ))
    (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 A.obj))
  have hF : F ≤ L := hN none
  have hΛ (i : κ) : Λ i ≤ L := hN (some i)
  -- The total length of the quotients `L ⧸ Λ i` is locally constant, and on each of the finitely
  -- many open and closed sets where it is constant the condition is cut out by an ideal.
  let D : LocallyConstant (PrimeSpectrum A.obj) ℤ := ∑ i, (wittDegree (Λ i) - wittDegree L)
  refine ⟨∏ d ∈ D.range_finite.toFinset,
    (Ideal.span {1 - PrimeSpectrum.fiberIdempotent D.isLocallyConstant d} ⊔
      wittTypeLeIdeal p A.obj ((∀ i, RelQuotient L (Λ i)) ⧸ LinearMap.range (toPiRelQuotient Λ hF))
        (fun _ : Unit ↦ (d - k).toNat)), fun K _ _ _ φ ↦ ?_⟩
  have hD : D (PrimeSpectrum.comap φ ⊥) = ∑ i, (((Λ i).awayNatCastBaseChange
      (WittVector.map φ)).degree - (L.awayNatCastBaseChange (WittVector.map φ)).degree) := by
    simp only [D, sum_apply, sub_apply, wittDegree_comap_bot]
  rw [length_quotient_iInf_le_iff_wittTypeLeIdeal hF hΛ φ k, ← hD, (RingHom.ker_isPrime φ).prod_le]
  simp only [Set.Finite.mem_toFinset, Set.mem_range, exists_exists_eq_and, sup_le_iff,
    Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_sub, map_one,
    PrimeSpectrum.map_fiberIdempotent_eq_ite, sub_eq_zero]
  refine ⟨fun ⟨x, hx, h⟩ ↦ ?_, fun h ↦ ⟨PrimeSpectrum.comap φ ⊥, by simp, h⟩⟩
  split_ifs at hx with hx'
  · rwa [← hx'] at h
  · exact absurd hx one_ne_zero

/-- **The colength of an intersection is semicontinuous.** For Witt vector lattices `F` and `Λ i`
over `A`, the condition that `F ⧸ (F ∩ ⋂ i, Λ i)` has length at most `k` at a point is closed: it is
cut out by an ideal of `A`. The intersection is formed after base change to the point, with which it
need not commute. -/
theorem exists_ideal_length_quotient_iInf_le_iff {κ : Type*}
    (F : (wittLatticeFunctor p n).obj A) (Λ : κ → (wittLatticeFunctor p n).obj A) (k : ℕ) :
    ∃ I : Ideal A.obj, ∀ ⦃K : Type v⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A.obj →+* K),
      I ≤ RingHom.ker φ ↔
        Module.length (𝕎 K) ((F.awayNatCastBaseChange (WittVector.map φ)).toSubmodule ⧸
          (⨅ i, ((Λ i).awayNatCastBaseChange (WittVector.map φ)).toSubmodule).comap
            (F.awayNatCastBaseChange (WittVector.map φ)).toSubmodule.subtype) ≤ k := by
  -- The condition is the conjunction of those for the finite subfamilies.
  choose I hI using fun s : Finset κ ↦
    exists_ideal_length_quotient_iInf_le_iff_of_finite F (fun i : s ↦ Λ i) k
  refine ⟨⨆ s, I s, fun K _ _ _ φ ↦ ?_⟩
  rw [iSup_le_iff, (Submodule.quotEquivOfEq _ _ (Submodule.comap_iInf _ _)).length_eq,
    Submodule.length_quotient_iInf_le_iff_forall_finset]
  refine forall_congr' fun s ↦ ?_
  rw [hI, (Submodule.quotEquivOfEq _ _ (Submodule.comap_iInf _ _)).length_eq,
    (Submodule.quotEquivOfEq _ _ iInf_subtype').length_eq]

/-- For Witt vector lattices `F` and `Λ i` over `A`, the points of `Spec A` at which
`F ⧸ (F ∩ ⋂ i, Λ i)` has length `k` form a locally closed set. -/
theorem exists_isLocallyClosed_length_quotient_iInf_eq_iff {κ : Type*}
    (F : (wittLatticeFunctor p n).obj A) (Λ : κ → (wittLatticeFunctor p n).obj A) (k : ℕ) :
    ∃ Z : Set (PrimeSpectrum A.obj), IsLocallyClosed Z ∧
      ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A.obj →+* K),
      PrimeSpectrum.comap φ ⊥ ∈ Z ↔
        Module.length (𝕎 K) ((F.awayNatCastBaseChange (WittVector.map φ)).toSubmodule ⧸
          (⨅ i, ((Λ i).awayNatCastBaseChange (WittVector.map φ)).toSubmodule).comap
            (F.awayNatCastBaseChange (WittVector.map φ)).toSubmodule.subtype) = k := by
  choose I hI using exists_ideal_length_quotient_iInf_le_iff.{u, u} F Λ
  -- The set where the length is less than `k` is closed.
  obtain ⟨D, hD, hDk⟩ : ∃ D : Set (PrimeSpectrum A.obj), IsClosed D ∧
      ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A.obj →+* K),
        PrimeSpectrum.comap φ ⊥ ∈ D ↔
          Module.length (𝕎 K) ((F.awayNatCastBaseChange (WittVector.map φ)).toSubmodule ⧸
            (⨅ i, ((Λ i).awayNatCastBaseChange (WittVector.map φ)).toSubmodule).comap
              (F.awayNatCastBaseChange (WittVector.map φ)).toSubmodule.subtype) < k := by
    cases k with
    | zero => exact ⟨∅, isClosed_empty, by simp⟩
    | succ k =>
      refine ⟨_, PrimeSpectrum.isClosed_zeroLocus (I k), fun K _ _ _ φ ↦ ?_⟩
      rw [PrimeSpectrum.comap_bot_mem_zeroLocus_iff, hI, Nat.cast_succ, ENat.lt_natCast_add_one_iff]
  refine ⟨PrimeSpectrum.zeroLocus (I k) ∩ Dᶜ,
    (PrimeSpectrum.isClosed_zeroLocus _).isLocallyClosed.inter hD.isOpen_compl.isLocallyClosed,
    fun K _ _ _ φ ↦ ?_⟩
  rw [Set.mem_inter_iff, Set.mem_compl_iff, PrimeSpectrum.comap_bot_mem_zeroLocus_iff, hI, hDk,
    not_lt, le_antisymm_iff]

variable (p n) in
/-- **The degree map.** The degree of Witt vector lattices, as a natural transformation from the
functor of lattices to the functor of locally constant integer valued functions on the spectrum. -/
noncomputable def wittDegreeHom :
    wittLatticeFunctor.{u} p n ⟶
      (isReducedFpAlgebra p).ι ⋙ PrimeSpectrum.locallyConstantFunctor.{u, 0} ℤ where
  app _ := ↾wittDegree
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro Λ
    -- The values of both functors and of `↾wittDegree` unfold to the two sides of `wittDegree_map`.
    exact wittDegree_map f Λ

@[simp]
theorem wittDegreeHom_app_apply (Λ : (wittLatticeFunctor p n).obj A) :
    dsimp% (wittDegreeHom p n).app A Λ = wittDegree Λ :=
  (rfl)

section ConstantDegree

variable (p n) in
/-- **The degree `d` part of the Witt vector lattice functor**: the subfunctor of lattices whose
degree is constant with value `d`. -/
noncomputable def wittDegreeSubfunctor (d : ℤ) : Subfunctor (wittLatticeFunctor.{u} p n) where
  obj _ := {Λ | wittDegree Λ = LocallyConstant.const _ d}
  map f Λ hΛ := by
    rw [Set.mem_ofPred_eq] at hΛ
    rw [Set.mem_preimage, Set.mem_ofPred_eq, wittDegree_map, hΛ]
    ext
    simp only [LocallyConstant.coe_comap_apply, LocallyConstant.coe_const, Function.const_apply]

variable {d : ℤ}

/-- A lattice lies in the degree `d` part exactly when its degree is constant with value `d`. -/
@[simp]
theorem mem_wittDegreeSubfunctor {Λ : (wittLatticeFunctor p n).obj A} :
    Λ ∈ (wittDegreeSubfunctor p n d).obj A ↔ wittDegree Λ = LocallyConstant.const _ d :=
  Iff.rfl

/-- A lattice lies in the degree `d` part exactly when its base change to every perfect field has
degree `d`. -/
theorem mem_wittDegreeSubfunctor_iff_forall_perfectField {Λ : (wittLatticeFunctor p n).obj A} :
    Λ ∈ (wittDegreeSubfunctor p n d).obj A ↔
      ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A.obj →+* K),
        (Λ.awayNatCastBaseChange (WittVector.map φ)).degree = d := by
  rw [mem_wittDegreeSubfunctor, wittDegree_eq_iff]
  simp only [LocallyConstant.coe_const, Function.const_apply]

/-- **The degree `d` part is open and closed.** A map `f : A → A'` of coefficient rings carries a
lattice `Λ` over `A` into the degree `d` part exactly when it sends to `1` the idempotent of `A`
cutting out the locus where `Λ` has degree `d`. -/
theorem map_mem_wittDegreeSubfunctor_iff (f : A ⟶ A') (Λ : (wittLatticeFunctor p n).obj A) :
    (wittLatticeFunctor p n).map f Λ ∈ (wittDegreeSubfunctor p n d).obj A' ↔
      f.hom.hom (PrimeSpectrum.fiberIdempotent (wittDegree Λ).isLocallyConstant d) = 1 := by
  rw [mem_wittDegreeSubfunctor, wittDegree_map, PrimeSpectrum.map_fiberIdempotent_comap,
    PrimeSpectrum.fiberIdempotent_eq_one_iff, LocallyConstant.ext_iff]
  simp only [LocallyConstant.toFun_eq_coe, LocallyConstant.coe_comap_apply, ContinuousMap.coe_mk,
    LocallyConstant.coe_const, Function.const_apply]

/-- Over a coefficient ring with connected spectrum, every lattice lies in the degree `d` part for
exactly one integer `d`. -/
theorem existsUnique_mem_wittDegreeSubfunctor [ConnectedSpace (PrimeSpectrum A.obj)]
    (Λ : (wittLatticeFunctor p n).obj A) : ∃! d, Λ ∈ (wittDegreeSubfunctor p n d).obj A := by
  obtain ⟨d, hd⟩ := (wittDegree Λ).exists_eq_const
  refine ⟨d, mem_wittDegreeSubfunctor.mpr hd, fun d' hd' ↦ ?_⟩
  simpa using LocallyConstant.congr_fun ((mem_wittDegreeSubfunctor.mp hd').symm.trans hd)
    (Classical.arbitrary _)

/-- **The bounded piece `Gr_{≤μ}` lies in the piece of degree `∑ i, μ i`**: all its lattices have
this degree. -/
theorem schubertWittLatticeSubfunctor_le_wittDegreeSubfunctor (μ : Fin n → ℕ) :
    schubertWittLatticeSubfunctor.{u} p n μ ≤ wittDegreeSubfunctor p n (∑ i, (μ i : ℤ)) :=
  fun _ _ hΛ ↦ mem_wittDegreeSubfunctor_iff_forall_perfectField.mpr fun _ _ _ _ φ ↦
    ((mem_schubertWittLatticeSubfunctor.mp hΛ).2 φ).degree_eq

variable (p n) in
/-- **The degree `d` part of the lattice functor on perfect `k`-algebras**: the lattices whose
degree is constant with value `d`. This is `TauCeti.AffineGrassmannian.wittDegreeSubfunctor` with
the `k`-algebra structure forgotten. -/
noncomputable def perfectAlgebraWittDegreeSubfunctor (k : Type v) [CommRing k] (d : ℤ) :
    Subfunctor (perfectAlgebraWittLatticeFunctor.{v, u} p n k) :=
  ((wittDegreeSubfunctor p n d).whiskerLeft
    (ObjectProperty.ιOfLE isPerfectFpAlgebra_le_isReducedFpAlgebra)).whiskerLeft _

section PerfectAlgebra

variable {k : Type v} [CommRing k]
  {S : (CommAlgCat.isPerfectFpAlgebra.{u} (R := k) p).FullSubcategory}

variable (p n k) in
/-- **The degree map on perfect `k`-algebras**: the degree of Witt vector lattices, as a natural map
from the Witt vector affine Grassmannian to locally constant integer valued functions. This is
`TauCeti.AffineGrassmannian.wittDegreeHom` with the `k`-algebra structure forgotten. -/
noncomputable def perfectAlgebraWittDegreeHom :
    perfectAlgebraWittLatticeFunctor.{v, u} p n k ⟶
      FunctorOfPoints.Perfect.locallyConstantFunctor p k ℤ :=
  Functor.whiskerLeft (CommAlgCat.perfectForgetToRing p k ⋙
    ObjectProperty.ιOfLE isPerfectFpAlgebra_le_isReducedFpAlgebra) (wittDegreeHom p n)

variable (p n k) in
/-- The degree map on perfect `k`-algebras is the restriction of
`TauCeti.AffineGrassmannian.wittDegreeHom` along the functor to reduced rings. -/
theorem perfectAlgebraWittDegreeHom_def :
    perfectAlgebraWittDegreeHom.{u, v} p n k = Functor.whiskerLeft
      (CommAlgCat.perfectForgetToRing p k ⋙
        ObjectProperty.ιOfLE isPerfectFpAlgebra_le_isReducedFpAlgebra) (wittDegreeHom p n) :=
  (rfl)

/-- The degree over a perfect `k`-algebra `S` is that over the reduced ring `S`. -/
@[simp↓]
theorem perfectAlgebraWittDegreeHom_app_apply
    (Λ : ProjectiveLattice (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj))
      (Fin n → Localization.Away (p : 𝕎 S.obj))) :
    (perfectAlgebraWittDegreeHom p n k).app S Λ =
      wittDegree (A := reducedFpAlgebraOfPerfect S) Λ :=
  (rfl)

/-- The degree `d` part over a perfect `k`-algebra `S` is that over the reduced ring `S`. -/
theorem perfectAlgebraWittDegreeSubfunctor_obj :
    (perfectAlgebraWittDegreeSubfunctor p n k d).obj S =
      (wittDegreeSubfunctor p n d).obj (reducedFpAlgebraOfPerfect S) :=
  (Subfunctor.whiskerLeft_obj _ _ S).trans (Subfunctor.whiskerLeft_obj _ _ _)

variable (p n k) in
/-- The degree `d` part is the locus where the degree map has the constant value `d`. -/
theorem levelSubfunctor_perfectAlgebraWittDegreeHom (d : ℤ) :
    FunctorOfPoints.Perfect.levelSubfunctor (perfectAlgebraWittDegreeHom.{u, v} p n k) d =
      perfectAlgebraWittDegreeSubfunctor p n k d := by
  ext S Λ
  exact FunctorOfPoints.Perfect.mem_levelSubfunctor.trans <|
    (iff_of_eq (congrArg (· = LocallyConstant.const _ d)
      (perfectAlgebraWittDegreeHom_app_apply Λ))).trans <|
    (mem_wittDegreeSubfunctor (A := reducedFpAlgebraOfPerfect S)).symm.trans <|
        iff_of_eq (congrArg (Λ ∈ ·) perfectAlgebraWittDegreeSubfunctor_obj.symm)

/-- A lattice over a perfect `k`-algebra lies in the degree `d` part exactly when its base change to
every perfect field has degree `d`. This is a `simp↓` lemma so that it fires before `simp` unfolds
the functor in the type of the membership. -/
@[simp↓]
theorem mem_perfectAlgebraWittDegreeSubfunctor
    {Λ : ProjectiveLattice (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj))
      (Fin n → Localization.Away (p : 𝕎 S.obj))} :
    Λ ∈ (perfectAlgebraWittDegreeSubfunctor p n k d).obj S ↔
      ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : S.obj →+* K),
        (Λ.awayNatCastBaseChange (WittVector.map φ)).degree = d :=
  (iff_of_eq (congrArg (Λ ∈ ·) perfectAlgebraWittDegreeSubfunctor_obj)).trans
    mem_wittDegreeSubfunctor_iff_forall_perfectField

/-- Over a perfect field `K` the degree `d` part consists of the lattices over `W(K)` of
degree `d`. -/
theorem mem_perfectAlgebraWittDegreeSubfunctor_field_iff {K : Type u} [Field K]
    [Algebra k K] {hK : CommAlgCat.isPerfectFpAlgebra p (CommAlgCat.of k K)}
    {Λ : ProjectiveLattice (𝕎 K) (Localization.Away (p : 𝕎 K))
      (Fin n → Localization.Away (p : 𝕎 K))} :
    Λ ∈ (perfectAlgebraWittDegreeSubfunctor p n k d).obj ⟨CommAlgCat.of k K, hK⟩ ↔
      Λ.degree = d := by
  have : CharP K p := hK.charP_of_nontrivial
  have : PerfectRing K p := hK.perfectRing
  refine (iff_of_eq (congrArg (Λ ∈ ·) perfectAlgebraWittDegreeSubfunctor_obj)).trans <|
    mem_wittDegreeSubfunctor.trans ?_
  rw [wittDegree_eq_const_degree]
  exact ⟨fun h ↦ LocallyConstant.congr_fun h ⊥, congrArg _⟩

end PerfectAlgebra

end ConstantDegree

section Order

/-- **The order of an invertible element of `W(A)[1/p]`.** The homomorphism from the units of
`W(A)[1/p]` to the locally constant integer valued functions on `Spec A` sending `u` to the degree
of the lattice `u W(A)`. Its value at a point is the `p`-adic valuation of `u` there
(`TauCeti.AffineGrassmannian.toAdd_wittOrd_comap_bot_eq_iff`). -/
noncomputable def wittOrd :
    (Localization.Away (p : 𝕎 A.obj))ˣ →*
      Multiplicative (LocallyConstant (PrimeSpectrum A.obj) ℤ) where
  toFun u := .ofAdd (wittDegree (GeneralLinearGroup.scalar (Fin 1) u •
    standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin 1)))
  map_one' := by rw [map_one, one_smul, wittDegree_standard, ofAdd_zero]
  map_mul' u v := by rw [map_mul, mul_smul, wittDegree_GL_smul, ofAdd_add]

theorem toAdd_wittOrd (u : (Localization.Away (p : 𝕎 A.obj))ˣ) :
    (wittOrd u).toAdd = wittDegree (GeneralLinearGroup.scalar (Fin 1) u •
      standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin 1)) :=
  (rfl)

/-- **The degree of a translate is the order of the determinant**: for `g ∈ GL_n(W(A)[1/p])`, the
degree of `g • Λ` is `ord (det g) + degree Λ`. -/
theorem wittDegree_GL_smul_eq_wittOrd_det_add
    (g : GL (Fin n) (Localization.Away (p : 𝕎 A.obj))) (Λ : (wittLatticeFunctor p n).obj A) :
    wittDegree (g • Λ) = (wittOrd g.det).toAdd + wittDegree Λ :=
  wittDegree_eq_iff.mpr fun K _ _ _ φ ↦ by
    rw [add_apply, toAdd_wittOrd, wittDegree_comap_bot, wittDegree_comap_bot,
      awayNatCastBaseChange_GL_smul, awayNatCastBaseChange_GL_smul, awayNatCastBaseChange_standard,
      degree_GL_smul_eq_degree_scalar_det_smul_add, GeneralLinearGroup.map_scalar,
      GeneralLinearGroup.map_det]

/-- **The order is the `p`-adic valuation at each point.** At the point of `Spec A` defined by a map
`φ : A → K` to a perfect field of characteristic `p`, the order of `u` is `k` exactly when the image
of `u` in `W(K)[1/p]` is `p ^ k` times a unit of `W(K)`. -/
theorem toAdd_wittOrd_comap_bot_eq_iff {K : Type v} [Field K] [CharP K p] [PerfectRing K p]
    (φ : A.obj →+* K) (u : (Localization.Away (p : 𝕎 A.obj))ˣ) (k : ℤ)
    (hK : IsUnit (algebraMap (𝕎 K) (Localization.Away (p : 𝕎 K)) p)) :
    (wittOrd u).toAdd (PrimeSpectrum.comap φ ⊥) = k ↔
      ∃ w : (𝕎 K)ˣ, Localization.awayNatCastMap p (WittVector.map φ) u.val =
        (hK.unit ^ k : (Localization.Away (p : 𝕎 K))ˣ) * algebraMap (𝕎 K) _ w := by
  -- In rank one, the lattices of degree `k` over `W(K)` are the translates of the standard lattice
  -- by `p ^ k`.
  have hdegree (Λ : ProjectiveLattice (𝕎 K) (Localization.Away (p : 𝕎 K)) (Fin 1 → _)) :
      Λ.degree = k ↔ GeneralLinearGroup.scalar (Fin 1) (hK.unit ^ k) • standard _ _ _ = Λ := by
    rw [← diagonal_const]
    refine ⟨fun h ↦ h ▸ diagonal_degree_eq (WittVector.irreducible p) hK Λ, fun h ↦ ?_⟩
    rw [← h, degree_diagonal (WittVector.irreducible p), Fin.sum_univ_one]
  rw [toAdd_wittOrd, wittDegree_comap_bot, awayNatCastBaseChange_GL_smul,
    awayNatCastBaseChange_standard, GeneralLinearGroup.map_scalar, hdegree]
  -- Two such translates are equal when their scalars differ by a unit of `W(K)`.
  rw [smul_standard_eq_smul_standard_iff, ← map_inv, ← map_mul,
    GeneralLinearGroup.scalar_mem_range_map_iff_of_injective
      (FaithfulSMul.algebraMap_injective _ _)]
  refine exists_congr fun w ↦ eq_inv_mul_iff_mul_eq.trans (eq_comm.trans ?_)
  simp [Units.ext_iff]

/-- The units of `W(A)` have order zero. -/
@[simp]
theorem wittOrd_map_algebraMap (w : (𝕎 A.obj)ˣ) :
    wittOrd (Units.map (algebraMap (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) :
      𝕎 A.obj →* Localization.Away (p : 𝕎 A.obj)) w) = 1 :=
  Multiplicative.toAdd.injective <| by
    rw [toAdd_wittOrd, ← GeneralLinearGroup.map_scalar, map_smul_standard, wittDegree_standard,
      toAdd_one]

/-- **Every locally constant function is an order.** For a locally constant function `d` on `Spec A`
let `e a ∈ A` be the idempotent cutting out the locus where `d = a`. The sum of the elements
`[e a] p ^ a` of `W(A)[1/p]`, over the finitely many values `a` of `d`, is a unit of order `d`. -/
theorem wittOrd_surjective : Function.Surjective (wittOrd (p := p) (A := A)) := by
  intro d
  have hA := IsLocalization.Away.algebraMap_isUnit
    (S := Localization.Away (p : 𝕎 A.obj)) (p : 𝕎 A.obj)
  have hd := d.toAdd.isLocallyConstant
  have he := ((PrimeSpectrum.completeOrthogonalIdempotents_fiberIdempotent hd
    (s := hd.range_finite.toFinset) (by simp)).teichmuller p).map
      (algebraMap (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)))
  have hu := he.isUnit_sum_smul (c := fun a ↦ (hA.unit ^ a.val).val) fun a _ ↦ Units.isUnit _
  refine ⟨hu.unit, Multiplicative.toAdd.injective <| LocallyConstant.coe_injective <|
    PrimeSpectrum.funext_of_forall_perfectField (isReducedFpAlgebra_iff.mp A.property).2
      fun K _ _ _ φ ↦ ?_⟩
  have hK := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 K)) (p : 𝕎 K)
  -- At the point of `φ` only the summand of the value `a = d (ker φ)` survives.
  have hpow (a : ℤ) : Localization.awayNatCastMap p (WittVector.map φ)
      (hA.unit ^ a).val = (hK.unit ^ a).val := by
    have h : Units.map (Localization.awayNatCastMap p (WittVector.map φ)).toMonoidHom hA.unit =
        hK.unit := Units.ext (by simp)
    rw [← h, ← map_zpow, Units.coe_map, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass]
  classical
  have hterm (a : ℤ) : Localization.awayNatCastMap p (WittVector.map φ) ((hA.unit ^ a).val •
      algebraMap (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj))
        (WittVector.teichmuller p (PrimeSpectrum.fiberIdempotent hd a))) =
        if d.toAdd (PrimeSpectrum.comap φ ⊥) = a then (hK.unit ^ a).val else 0 := by
    rw [smul_eq_mul, map_mul, hpow, Localization.awayNatCastMap_algebraMap,
      WittVector.map_teichmuller, PrimeSpectrum.map_fiberIdempotent_eq_ite]
    simp only [LocallyConstant.toFun_eq_coe]
    split_ifs <;> simp
  refine (toAdd_wittOrd_comap_bot_eq_iff φ _ _ hK).mpr ⟨1, ?_⟩
  rw [IsUnit.unit_spec, map_sum, Finset.sum_congr rfl fun a _ ↦ hterm a.val,
    Finset.sum_coe_sort hd.range_finite.toFinset fun a ↦
      if d.toAdd (PrimeSpectrum.comap φ ⊥) = a then (hK.unit ^ a).val else 0,
    Finset.sum_ite_eq, ite_eq_left (by simp), Units.val_one, map_one, mul_one]

variable (n) in
/-- Every locally constant integer valued function is the order of the determinant of a matrix in
`GL_n(W(A)[1/p])`, for `n ≥ 1`. -/
theorem exists_wittOrd_det_eq [NeZero n] (d : LocallyConstant (PrimeSpectrum A.obj) ℤ) :
    ∃ g : GL (Fin n) (Localization.Away (p : 𝕎 A.obj)), (wittOrd g.det).toAdd = d :=
  let ⟨g, hg⟩ := (wittOrd_surjective.comp GeneralLinearGroup.det_surjective) (.ofAdd d)
  ⟨g, congrArg Multiplicative.toAdd hg⟩

/-- Every locally constant integer valued function is the degree of a lattice, for `n ≥ 1`. -/
theorem wittDegree_surjective [NeZero n] :
    Function.Surjective (wittDegree : (wittLatticeFunctor p n).obj A → _) := fun d ↦
  let ⟨g, hg⟩ := exists_wittOrd_det_eq n d
  ⟨g • standard _ _ _, by
    rw [wittDegree_GL_smul_eq_wittOrd_det_add, hg, wittDegree_standard, add_zero]⟩

/-- Every locally constant integer valued function on the spectrum of a perfect `k`-algebra is the
degree of a lattice, for `n ≥ 1`. -/
theorem perfectAlgebraWittDegreeHom_app_surjective [NeZero n] {k : Type v} [CommRing k]
    (S : (CommAlgCat.isPerfectFpAlgebra.{u} (R := k) p).FullSubcategory) :
    Function.Surjective ((perfectAlgebraWittDegreeHom p n k).app S) := fun d ↦
  let ⟨Λ, hΛ⟩ := wittDegree_surjective (A := reducedFpAlgebraOfPerfect S) d
  ⟨Λ, (perfectAlgebraWittDegreeHom_app_apply Λ).trans hΛ⟩

section Perfect

variable [PerfectRing A.obj p]

/-- **Rank one lattices over a perfect ring are determined by their degree.** -/
theorem wittDegree_injective_fin_one :
    Function.Injective (wittDegree : (wittLatticeFunctor p 1).obj A → _) := by
  have key {Λ Λ' : (wittLatticeFunctor p 1).obj A} (h : wittDegree Λ = wittDegree Λ') : Λ ≤ Λ' :=
    (le_iff_forall_perfectField (isReducedFpAlgebra_iff.mp A.property).2).mpr fun K _ _ _ φ ↦ by
      refine ((degree_bijective_fin_one (𝕎 K) (Localization.Away (p : 𝕎 K))).injective ?_).le
      rw [← wittDegree_comap_bot, ← wittDegree_comap_bot, h]
  exact fun Λ Λ' h ↦ le_antisymm (key h) (key h.symm)

/-- **The Witt vector affine Grassmannian of the multiplicative group.** Over a perfect ring `A`,
the degree is a bijection from the lattices in `W(A)[1/p]` to the locally constant integer valued
functions on `Spec A`. -/
theorem wittDegree_bijective_fin_one :
    Function.Bijective (wittDegree : (wittLatticeFunctor p 1).obj A → _) :=
  ⟨wittDegree_injective_fin_one, wittDegree_surjective⟩

/-- Over a perfect ring `A`, every lattice in `W(A)[1/p]` is `u W(A)` for an invertible element `u`
of `W(A)[1/p]`. In particular it is free. -/
theorem exists_scalar_smul_standard_eq (Λ : (wittLatticeFunctor p 1).obj A) :
    ∃ u : (Localization.Away (p : 𝕎 A.obj))ˣ, GeneralLinearGroup.scalar (Fin 1) u •
      standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin 1) = Λ :=
  let ⟨u, hu⟩ := wittOrd_surjective (.ofAdd (wittDegree Λ))
  ⟨u, wittDegree_injective_fin_one (by rw [← toAdd_wittOrd, hu, toAdd_ofAdd])⟩

/-- Over a perfect ring `A`, the units of `W(A)[1/p]` of order zero are the units of `W(A)`. With
`TauCeti.AffineGrassmannian.wittOrd_surjective` this is the short exact sequence
`1 → W(A)ˣ → W(A)[1/p]ˣ → LocallyConstant (Spec A) ℤ → 0`. -/
theorem ker_wittOrd :
    (wittOrd (p := p) (A := A)).ker =
      (Units.map (algebraMap (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) :
        𝕎 A.obj →* Localization.Away (p : 𝕎 A.obj))).range := by
  ext u
  rw [MonoidHom.mem_ker, ← GeneralLinearGroup.scalar_mem_range_map_iff_of_injective (n := Fin 1)
    (FaithfulSMul.algebraMap_injective _ _), ← stabilizer_standard, MulAction.mem_stabilizer_iff,
    ← wittDegree_injective_fin_one.eq_iff, wittDegree_standard, ← toAdd_wittOrd, toAdd_eq_zero]

end Perfect

end Order

variable (p) in
/-- **The Witt vector affine Grassmannian of the multiplicative group is the discrete space `ℤ`.**
On perfect rings, the functor of Witt vector lattices of rank one is isomorphic to the functor of
locally constant integer valued functions on the spectrum, by the degree. -/
noncomputable def perfectWittLatticeFunctorOneIso :
    perfectWittLatticeFunctor.{u} p 1 ≅
      (isPerfectFpAlgebra p).ι ⋙ PrimeSpectrum.locallyConstantFunctor.{u, 0} ℤ :=
  NatIso.ofComponents (fun A ↦
    let A' := (ObjectProperty.ιOfLE isPerfectFpAlgebra_le_isReducedFpAlgebra).obj A
    have : PerfectRing A'.obj p := (isPerfectFpAlgebra_iff.mp A.property).1
    (Equiv.ofBijective _ (wittDegree_bijective_fin_one (A := A'))).toIso)
    fun f ↦ (wittDegreeHom p 1).naturality
      ((ObjectProperty.ιOfLE isPerfectFpAlgebra_le_isReducedFpAlgebra).map f)

@[simp]
theorem perfectWittLatticeFunctorOneIso_hom_app_apply
    {A : (isPerfectFpAlgebra.{u} p).FullSubcategory} (Λ : (perfectWittLatticeFunctor p 1).obj A) :
    dsimp% (perfectWittLatticeFunctorOneIso p).hom.app A Λ = wittDegree Λ :=
  (rfl)

end TauCeti.AffineGrassmannian
