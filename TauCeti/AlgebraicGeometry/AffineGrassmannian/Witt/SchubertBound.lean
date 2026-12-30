/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Incidence
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Perfect
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.QuotientType
public import TauCeti.RingTheory.WittVector.TypeLocus
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.RelativePosition.Basic
import TauCeti.RingTheory.Filtration.Demazure.BaseChange
import TauCeti.RingTheory.Perfect.PerfectClosure
import TauCeti.RingTheory.Spectrum.Prime.RingHom
import TauCeti.RingTheory.WittVector.Defs
import TauCeti.RingTheory.WittVector.ExactType
import TauCeti.RingTheory.WittVector.MapEquiv
import TauCeti.RingTheory.WittVector.Tensor.Product

/-!
# The bounded pieces of the functor of Witt vector lattices

Let `p` be a prime and `μ : Fin n → ℕ`. This file defines the bounded piece `Gr_{≤μ}` of the functor
of Witt vector lattices of `GL_n` (`TauCeti.AffineGrassmannian.wittLatticeFunctor`). Its points over
a reduced ring `A` with `p = 0` are the lattices `Λ ⊆ W(A)ⁿ` such that, for every map from `A` to a
perfect field `K` of characteristic `p`, the quotient `W(K)ⁿ ⧸ Λ_K` has type at most `μ` in the
dominance order (`TauCeti.AffineGrassmannian.schubertWittLatticeSubfunctor`).

The main result is that `Gr_{≤μ}` is closed: for a lattice `Λ` over a coefficient ring `A` there is
an ideal `I` of `A` such that a map `A → A'` to a perfect ring carries `Λ` into `Gr_{≤μ}` exactly
when it kills `I`. Quotient type at most `μ` is relative position at most `μ` with respect to the
standard lattice, so this is a case of the closedness of bounded relative position
(`TauCeti.AffineGrassmannian.exists_ideal_hasWittRelativePositionLE_iff`).

For a lattice with `p ^ m W(A)ⁿ ⊆ Λ ⊆ W(A)ⁿ` the equations are explicit
(`TauCeti.AffineGrassmannian.hasQuotientTypeLE_awayNatCastBaseChange_iff`): Fitting ideals cut out
the points where the type `ν` of `W(K)ⁿ ⧸ Λ_K` satisfies `∑ i, min k (μ i) ≤ ∑ i, min k (ν i)` for
all `k` (`TauCeti.wittTypeLeIdeal`). For type at most `μ` the totals of `μ` and `ν` must also agree.
The inequalities give `∑ i, μ i ≤ ∑ i, ν i`, and the reverse inequality says that
`Λ_K ⧸ p ^ m W(K)ⁿ` has length at least `m n - ∑ i, μ i`, which is a condition of the same kind for
the quotient `Λ ⧸ p ^ m W(A)ⁿ`.

Over a perfect field `k`, the points of `Gr_{≤μ}` are the lattices `Λ ⊆ W(k)ⁿ` for which
`W(k)ⁿ ⧸ Λ` has type at most `μ`, or equivalently carries a Demazure filtration of type `μ`. Over
any coefficient ring, a lattice `Λ ⊆ W(A)ⁿ` whose quotient carries such a filtration lies in
`Gr_{≤μ}`.

The locus `Gr_μ` of lattices whose quotient has type exactly `μ` at every point
(`TauCeti.AffineGrassmannian.schubertCellWittLatticeSubfunctor`) is open in `Gr_{≤μ}`. At perfect
fields, its complement is the union of the closed subfunctors `Gr_{≤ν}` for the finitely many `ν`
strictly below `μ` in the dominance order. If `Λ ⊆ W(A)ⁿ` and `W(A)ⁿ ⧸ Λ` has a Demazure filtration
of type `μ`, then `Λ` lies in `Gr_μ` exactly when this filtration is the `p`-adic one. Over a
perfect ring, the `p`-adic filtration is such a filtration for every `Λ` in `Gr_μ`.

The definition is pointwise, so it is meant for perfect rings, where perfect fields detect
inclusions of lattices (`TauCeti.AffineGrassmannian.le_iff_forall_perfectField`). Over other reduced
rings they do not. For example, over the field `A = 𝔽_p(t)` the lattices `p W(A)` and `V[t] W(A)`,
where `V` is the Verschiebung, are different, but they have the same base change to every perfect
field, since `V[t] = p [t ^ (1 / p)]` there.

## Main definitions

* `TauCeti.AffineGrassmannian.schubertWittLatticeSubfunctor p n μ`: the bounded piece `Gr_{≤μ}`.
* `TauCeti.AffineGrassmannian.schubertCellWittLatticeSubfunctor p n μ`: the locus `Gr_μ` of exact
  type `μ`.
* `TauCeti.AffineGrassmannian.perfectAlgebraSchubertWittLattice p n μ k`,
  `TauCeti.AffineGrassmannian.perfectAlgebraSchubertCellWittLattice p n μ k`: the functors of
  points of `Gr_{≤μ}` and `Gr_μ` on perfect `k`-algebras, for a commutative ring `k`.

## Main results

* `TauCeti.AffineGrassmannian.hasQuotientTypeLE_awayNatCastBaseChange_iff`: explicit equations for
  the locus where a lattice between `p ^ m W(A)ⁿ` and `W(A)ⁿ` has quotient type at most `μ`.
* `TauCeti.AffineGrassmannian.exists_ideal_map_mem_schubertWittLatticeSubfunctor_iff`: `Gr_{≤μ}` is
  closed.
* `TauCeti.AffineGrassmannian.map_mem_schubertWittLatticeSubfunctor_iff`: membership in `Gr_{≤μ}` is
  reflected along injective maps from a perfect ring.
* `TauCeti.AffineGrassmannian.mem_schubertWittLatticeSubfunctor_iff_hasQuotientTypeLE`,
  `TauCeti.AffineGrassmannian.mem_schubertWittLatticeSubfunctor_iff_nonempty_demazureFiltration`:
  the points of `Gr_{≤μ}` over a perfect field.
* `TauCeti.AffineGrassmannian.mem_schubertWittLatticeSubfunctor_of_demazureFiltration`: a lattice
  with a Demazure filtration of type `μ` on its quotient lies in `Gr_{≤μ}`.
* `TauCeti.AffineGrassmannian.mem_schubertWittLatticeSubfunctor_of_hasDeterminant`,
  `TauCeti.AffineGrassmannian.mem_schubertWittLatticeSubfunctor_single_iff_hasDeterminant`:
  lattices of determinant `p ^ N` lie in the bounded piece for `(N, 0, …, 0)`, and over a perfect
  field there are no others.
* `TauCeti.AffineGrassmannian.schubertWittLatticeSubfunctor_mono`: `Gr_{≤μ}` increases with `μ` in
  the dominance order.
* `TauCeti.AffineGrassmannian.schubertWittLatticeSubfunctor_obj_subset_bounded`: on perfect rings,
  the lattices in `Gr_{≤μ}` contain `p ^ m W(A)ⁿ` when no part of `μ` exceeds `m`.
* `TauCeti.AffineGrassmannian.exists_ideal_map_mem_schubertCellWittLatticeSubfunctor_iff`: `Gr_μ` is
  open in `Gr_{≤μ}`.
* `TauCeti.AffineGrassmannian.mem_schubertCellWittLatticeSubfunctor_of_demazureFiltration`: a
  lattice lies in `Gr_μ` if the `p`-adic filtration of its quotient is a Demazure filtration of type
  `μ`.
* `TauCeti.AffineGrassmannian.mem_schubertCellWittLatticeSubfunctor_iff_exists_demazureFiltration`:
  over a perfect ring, `Λ` lies in `Gr_μ` exactly when the `p`-adic filtration of `W(A)ⁿ ⧸ Λ` is a
  Demazure filtration of type `μ`.
* `TauCeti.AffineGrassmannian.N_eq_pow_smul_top_of_mem_schubertCellWittLatticeSubfunctor`: over
  `Gr_μ`, every Demazure filtration of type `μ` is the `p`-adic one.
* `TauCeti.AffineGrassmannian.exists_ideal_perfectAlgebraWittLatticeFunctor_map_eq_iff`,
  `TauCeti.AffineGrassmannian.exists_ideal_perfectAlgebraSchubertWittLattice_map_eq_iff`: on
  perfect `k`-algebras, equality of two lattices is a closed condition.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §§7–8.
* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §1.
-/

public section

open CategoryTheory IsLocalRing Module
open scoped TensorProduct

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

universe v u

variable {p : ℕ} [Fact p.Prime]

local notation "𝕎" => WittVector p

section Ideal

variable {ι : Type*} [Fintype ι] {A : Type*} [CommRing A]
  [FaithfulSMul (WittVector p A) (Localization.Away (p : WittVector p A))]
  {K : Type*} [Field K] [CharP K p] [PerfectRing K p]

/-- **Quotient type at most `μ` is a closed condition.** Let `Λ` be a `W(A)`-lattice with
`p ^ m W(A)^ι ⊆ Λ ⊆ W(A)^ι`, and let `ψ` be a ring map from `A` to a perfect field `K` of
characteristic `p`. The base change of `Λ` along `W(ψ)` has quotient type at most `μ` exactly when
`ψ` kills two ideals. Write `Λ_K` for the base change. The first ideal cuts out the locus where the
type `ν` of `W(K)^ι ⧸ Λ_K` satisfies `∑ i, min k (μ i) ≤ ∑ i, min k (ν i)` for all `k`. The second
cuts out the locus where `Λ_K ⧸ p ^ m W(K)^ι` has length at least `m #ι - ∑ i, μ i`, which bounds
the length of `W(K)^ι ⧸ Λ_K` above by `∑ i, μ i`. -/
theorem hasQuotientTypeLE_awayNatCastBaseChange_iff [DecidableEq ι] {μ : ι → ℕ} {m : ℕ}
    {Λ : ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A)) (ι → Localization.Away (p : 𝕎 A))}
    (hΛ : Λ ≤ standard (𝕎 A) (Localization.Away (p : 𝕎 A)) ι)
    (hm : diagonal (fun _ ↦ (m : ℤ)) (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 A)) ≤ Λ)
    (ψ : A →+* K) :
    (Λ.awayNatCastBaseChange (WittVector.map ψ)).HasQuotientTypeLE μ ↔
      wittTypeLeIdeal p A (RelQuotient (standard (𝕎 A) (Localization.Away (p : 𝕎 A)) ι) Λ) μ ⊔
        wittTypeLeIdeal p A (RelQuotient Λ
          (diagonal (fun _ ↦ (m : ℤ)) (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 A))))
            (fun _ : Unit ↦ Fintype.card ι * m - ∑ i, μ i) ≤ RingHom.ker ψ := by
  obtain ⟨ν, ⟨f⟩⟩ := exists_linearEquiv_relQuotient_standard (Submonoid.powers (p : 𝕎 K))
    (Λ.awayNatCastBaseChange (WittVector.map ψ))
  have hΛK := awayNatCastBaseChange_mono (WittVector.map ψ) hΛ
  rw [awayNatCastBaseChange_standard] at hΛK
  rw [hasQuotientTypeLE_iff_sum_min_le hΛK f]
  rw [← awayNatCastBaseChange_standard (WittVector.map ψ)] at f
  exact (wittTypeLeIdeal_relQuotient_sup_le_ker_iff hΛ hm (diagonal_const _ _) ψ f).symm

/-- **Demazure filtrations bound the quotient type.** If the quotient `W(A)^ι ⧸ Λ` of a lattice
`Λ ⊆ W(A)^ι` carries a Demazure filtration of type `μ` for the ideal `(p)`, then the base change of
`Λ` along `W(ψ)` has quotient type at most `μ` for every ring map `ψ` from `A` to a perfect field of
characteristic `p`. -/
theorem hasQuotientTypeLE_awayNatCastBaseChange_of_demazureFiltration {μ : ι → ℕ}
    {Λ : ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A)) (ι → Localization.Away (p : 𝕎 A))}
    (hΛ : Λ ≤ standard (𝕎 A) (Localization.Away (p : 𝕎 A)) ι)
    (F : (Ideal.span {(p : 𝕎 A)}).DemazureFiltration μ
      (RelQuotient (standard (𝕎 A) (Localization.Away (p : 𝕎 A)) ι) Λ)) (ψ : A →+* K) :
    (Λ.awayNatCastBaseChange (WittVector.map ψ)).HasQuotientTypeLE μ := by
  let := (WittVector.map (p := p) ψ).toAlgebra
  have hΛK := awayNatCastBaseChange_mono (WittVector.map ψ) hΛ
  have e := relQuotientAwayNatCastBaseChangeEquiv (WittVector.map ψ) hΛ
  rw [awayNatCastBaseChange_standard] at hΛK e
  obtain ⟨ν, ⟨f⟩⟩ := exists_linearEquiv_relQuotient_standard (Submonoid.powers (p : 𝕎 K))
    (Λ.awayNatCastBaseChange (WittVector.map ψ))
  -- `W(K)` has no `p`-torsion, so the filtration base changes to `W(K)`.
  have F' := F.baseChange (𝕎 K) WittVector.lTensor_subtype_span_p_injective_of_isReduced
  have hI : (Ideal.span {(p : 𝕎 A)}).map (algebraMap (𝕎 A) (𝕎 K)) = maximalIdeal (𝕎 K) := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast,
      (WittVector.irreducible p).maximalIdeal_eq]
  rw [hI] at F'
  exact (hasQuotientTypeLE_iff_sum_min_le hΛK f).mpr
    ((Ideal.DemazureFiltration.nonempty_iff_sum_min_le (e.trans f)).mp ⟨F'⟩)

end Ideal

variable {n : ℕ}

variable (p n) in
/-- **The bounded piece `Gr_{≤μ}` of the Witt vector lattice functor.** For `μ : Fin n → ℕ`, the
subfunctor of lattices `Λ ⊆ W(A)ⁿ` such that, for every ring map `φ` from `A` to a perfect field `K`
of characteristic `p`, the quotient of `W(K)ⁿ` by the base change of `Λ` has type at most `μ` in the
dominance order (`TauCeti.ProjectiveLattice.HasQuotientTypeLE`). -/
noncomputable def schubertWittLatticeSubfunctor (μ : Fin n → ℕ) :
    Subfunctor (wittLatticeFunctor.{u} p n) where
  obj A := {Λ | Λ ≤ standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n) ∧
    ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A.obj →+* K),
      (Λ.awayNatCastBaseChange (WittVector.map φ)).HasQuotientTypeLE μ}
  map f Λ hΛ := by
    refine ⟨?_, fun K _ _ _ φ ↦ ?_⟩
    · rw [← awayNatCastBaseChange_standard (WittVector.map f.hom.hom)]
      exact awayNatCastBaseChange_mono _ hΛ.1
    · rw [wittLatticeFunctor_map_apply, ← awayNatCastBaseChange_comp, ← WittVector.map_comp]
      exact hΛ.2 (φ.comp f.hom.hom)

variable {μ : Fin n → ℕ} {A A' : (isReducedFpAlgebra.{u} p).FullSubcategory}

/-- A lattice lies in the bounded piece `Gr_{≤μ}` exactly when it is contained in the standard
lattice and has quotient type at most `μ` at every map to a perfect field. -/
theorem mem_schubertWittLatticeSubfunctor {Λ : (wittLatticeFunctor p n).obj A} :
    Λ ∈ (schubertWittLatticeSubfunctor p n μ).obj A ↔
      Λ ≤ standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n) ∧
        ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A.obj →+* K),
          (Λ.awayNatCastBaseChange (WittVector.map φ)).HasQuotientTypeLE μ :=
  Iff.rfl

/-- Over a perfect ring, a lattice lies in the bounded piece `Gr_{≤μ}` as soon as it has quotient
type at most `μ` at every map to a perfect field: it is then contained in the standard lattice. -/
theorem mem_schubertWittLatticeSubfunctor_iff_forall_perfectField [PerfectRing A.obj p]
    {Λ : (wittLatticeFunctor p n).obj A} :
    Λ ∈ (schubertWittLatticeSubfunctor p n μ).obj A ↔
      ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A.obj →+* K),
        (Λ.awayNatCastBaseChange (WittVector.map φ)).HasQuotientTypeLE μ :=
  and_iff_right_of_imp fun h ↦
    (le_iff_forall_perfectField (isReducedFpAlgebra_iff.mp A.property).2).mpr fun K _ _ _ φ ↦ by
      rw [awayNatCastBaseChange_standard]
      exact (h φ).le_standard

/-- **`Gr_{≤μ}` is closed among the lattices contained in the standard lattice.** For a lattice
`Λ ⊆ W(A)ⁿ` there is an ideal `I` of `A` such that a map `f : A → A'` of coefficient rings carries
`Λ` into `Gr_{≤μ}` exactly when `f` kills `I`. -/
theorem exists_ideal_map_mem_schubertWittLatticeSubfunctor_iff_of_le_standard
    (μ : Fin n → ℕ) {Λ : (wittLatticeFunctor p n).obj A}
    (hΛ : Λ ≤ standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n)) :
    ∃ I : Ideal A.obj, ∀ {A' : (isReducedFpAlgebra.{u} p).FullSubcategory} (f : A ⟶ A'),
      (wittLatticeFunctor p n).map f Λ ∈ (schubertWittLatticeSubfunctor p n μ).obj A' ↔
        I ≤ RingHom.ker f.hom.hom := by
  obtain ⟨I, hI⟩ := exists_ideal_hasWittRelativePositionLE_iff (fun i ↦ (μ i : ℤ))
    (standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n)) Λ
  refine ⟨I, fun {A'} f ↦ ?_⟩
  have hle := awayNatCastBaseChange_mono (WittVector.map f.hom.hom) hΛ
  rw [awayNatCastBaseChange_standard] at hle
  rw [mem_schubertWittLatticeSubfunctor, wittLatticeFunctor_map_apply, and_iff_right hle,
    ← hasWittRelativePositionLE_standard_natCast_iff,
    ← hI (isReducedFpAlgebra_iff.mp A'.property).2 f.hom.hom, awayNatCastBaseChange_standard]

/-- **The bounded piece `Gr_{≤μ}` is closed.** For a Witt vector lattice `Λ` over a coefficient ring
`A` there is an ideal `I` of `A` such that a map `f : A → A'` to a perfect ring carries `Λ` into
`Gr_{≤μ}` exactly when `f` kills `I`. -/
theorem exists_ideal_map_mem_schubertWittLatticeSubfunctor_iff
    (μ : Fin n → ℕ) (Λ : (wittLatticeFunctor p n).obj A) :
    ∃ I : Ideal A.obj, ∀ {A' : (isReducedFpAlgebra.{u} p).FullSubcategory} [PerfectRing A'.obj p]
      (f : A ⟶ A'), (wittLatticeFunctor p n).map f Λ ∈
        (schubertWittLatticeSubfunctor p n μ).obj A' ↔ I ≤ RingHom.ker f.hom.hom := by
  obtain ⟨I, hI⟩ := exists_ideal_hasWittRelativePositionLE_iff (fun i ↦ (μ i : ℤ))
    (standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n)) Λ
  refine ⟨I, fun {A'} _ f ↦ ?_⟩
  rw [mem_schubertWittLatticeSubfunctor_iff_forall_perfectField, wittLatticeFunctor_map_apply,
    ← hasWittRelativePositionLE_standard_natCast_iff,
    ← hI (isReducedFpAlgebra_iff.mp A'.property).2 f.hom.hom, awayNatCastBaseChange_standard]

/-- **Membership in `Gr_{≤μ}` is reflected along injective maps** `A → A'` with `A` perfect. -/
theorem map_mem_schubertWittLatticeSubfunctor_iff [PerfectRing A.obj p] (f : A ⟶ A')
    (hf : Function.Injective f.hom.hom) {Λ : (wittLatticeFunctor p n).obj A} :
    (wittLatticeFunctor p n).map f Λ ∈ (schubertWittLatticeSubfunctor p n μ).obj A' ↔
      Λ ∈ (schubertWittLatticeSubfunctor p n μ).obj A := by
  refine ⟨fun h ↦ ?_, fun h ↦ (schubertWittLatticeSubfunctor p n μ).map f h⟩
  -- The ideal `I` cutting out the locus in `Spec A` where `Λ` lies in `Gr_{≤μ}` maps to zero in
  -- every perfect field over `A'`, hence in the reduced ring `A'`, so it is zero.
  obtain ⟨I, hI⟩ := exists_ideal_map_mem_schubertWittLatticeSubfunctor_iff μ Λ
  have hid := hI (𝟙 A)
  rw [(wittLatticeFunctor p n).map_id] at hid
  refine hid.mpr fun a ha ↦ hf ?_
  have hA' := isReducedFpAlgebra_iff.mp A'.property
  have := hA'.1
  rw [map_zero]
  refine eq_zero_of_forall_map_perfectField_eq_zero p hA'.2 fun K _ _ _ φ ↦ ?_
  let g : A' ⟶ ⟨CommRingCat.of K, isReducedFpAlgebra_of_charP⟩ :=
    ObjectProperty.homMk (CommRingCat.ofHom φ)
  have : PerfectRing (CommRingCat.of K) p := ‹PerfectRing K p›
  have hg := (schubertWittLatticeSubfunctor p n μ).map g h
  rw [Set.mem_preimage, ← Functor.map_comp_apply] at hg
  exact (hI (f ≫ g)).mp hg ha

/-- **Lattices with a Demazure filtration lie in `Gr_{≤μ}`.** If `Λ ⊆ W(A)ⁿ` is a lattice and
`W(A)ⁿ ⧸ Λ` carries a Demazure filtration of type `μ` for the ideal `(p)`, then `Λ` lies in
`Gr_{≤μ}`. -/
theorem mem_schubertWittLatticeSubfunctor_of_demazureFiltration {Λ : (wittLatticeFunctor p n).obj A}
    (hΛ : Λ ≤ standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n))
    (F : (Ideal.span {(p : 𝕎 A.obj)}).DemazureFiltration μ
      (RelQuotient (standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n)) Λ)) :
    Λ ∈ (schubertWittLatticeSubfunctor p n μ).obj A := by
  exact ⟨hΛ, fun K _ _ _ φ ↦
    hasQuotientTypeLE_awayNatCastBaseChange_of_demazureFiltration hΛ F φ⟩

/-- **The points of `Gr_{≤μ}` over a perfect field** `k` are the lattices `Λ ⊆ W(k)ⁿ` whose quotient
has type at most `μ`. -/
theorem mem_schubertWittLatticeSubfunctor_iff_hasQuotientTypeLE {k : Type u} [Field k] [CharP k p]
    [PerfectRing k p] (hk : isReducedFpAlgebra p (CommRingCat.of k))
    {Λ : (wittLatticeFunctor p n).obj ⟨CommRingCat.of k, hk⟩} :
    Λ ∈ (schubertWittLatticeSubfunctor p n μ).obj ⟨CommRingCat.of k, hk⟩ ↔
      ProjectiveLattice.HasQuotientTypeLE (R := 𝕎 k) μ Λ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hid : Λ.awayNatCastBaseChange (WittVector.map (RingHom.id k)) = Λ := by
      rw [WittVector.map_id]
      exact awayNatCastBaseChange_id Λ
    exact hid ▸ h.2 (RingHom.id k)
  · obtain ⟨hΛ, ⟨F⟩⟩ := hasQuotientTypeLE_iff_nonempty_demazureFiltration.mp h
    rw [(WittVector.irreducible p).maximalIdeal_eq] at F
    exact mem_schubertWittLatticeSubfunctor_of_demazureFiltration hΛ F

/-- **Demazure filtrations and `Gr_{≤μ}` over a perfect field.** Over a perfect field `k`, the
points of `Gr_{≤μ}` are the lattices `Λ ⊆ W(k)ⁿ` for which `W(k)ⁿ ⧸ Λ` carries a Demazure filtration
of type `μ`. -/
theorem mem_schubertWittLatticeSubfunctor_iff_nonempty_demazureFiltration {k : Type u} [Field k]
    [CharP k p] [PerfectRing k p] (hk : isReducedFpAlgebra p (CommRingCat.of k))
    {Λ : (wittLatticeFunctor p n).obj ⟨CommRingCat.of k, hk⟩} :
    Λ ∈ (schubertWittLatticeSubfunctor p n μ).obj ⟨CommRingCat.of k, hk⟩ ↔
      Λ ≤ standard (𝕎 k) (Localization.Away (p : 𝕎 k)) (Fin n) ∧
        Nonempty ((Ideal.span {(p : 𝕎 k)}).DemazureFiltration μ
          (RelQuotient (standard (𝕎 k) (Localization.Away (p : 𝕎 k)) (Fin n)) Λ)) := by
  rw [mem_schubertWittLatticeSubfunctor_iff_hasQuotientTypeLE,
    hasQuotientTypeLE_iff_nonempty_demazureFiltration, (WittVector.irreducible p).maximalIdeal_eq]

/-- **Lattices of determinant `p ^ N` have type at most `(N, 0, …, 0)`.** A lattice `Λ ⊆ W(A)ⁿ`
whose maximal minors generate the ideal `(p ^ N)` lies in the bounded piece for `(N, 0, …, 0)`. The
position of the part `N` does not matter. -/
theorem mem_schubertWittLatticeSubfunctor_of_hasDeterminant {Λ : (wittLatticeFunctor p n).obj A}
    {N : ℕ} (h : Λ.HasDeterminant (p ^ N : 𝕎 A.obj)) (i : Fin n) :
    Λ ∈ (schubertWittLatticeSubfunctor p n (Pi.single i N)).obj A := by
  refine ⟨h.le_standard, fun K _ _ _ φ ↦ ?_⟩
  rw [hasQuotientTypeLE_single_iff (WittVector.irreducible p)]
  simpa using h.awayNatCastBaseChange (WittVector.map φ)

/-- Over a perfect field `k`, the bounded piece for `(N, 0, …, 0)` consists of the lattices of
determinant `p ^ N`. -/
theorem mem_schubertWittLatticeSubfunctor_single_iff_hasDeterminant {k : Type u} [Field k]
    [CharP k p] [PerfectRing k p] (hk : isReducedFpAlgebra p (CommRingCat.of k))
    {Λ : (wittLatticeFunctor p n).obj ⟨CommRingCat.of k, hk⟩} (i : Fin n) {N : ℕ} :
    Λ ∈ (schubertWittLatticeSubfunctor p n (Pi.single i N)).obj ⟨CommRingCat.of k, hk⟩ ↔
      ProjectiveLattice.HasDeterminant (B := 𝕎 k) (p ^ N) Λ :=
  (mem_schubertWittLatticeSubfunctor_iff_hasQuotientTypeLE hk).trans <|
    hasQuotientTypeLE_single_iff (WittVector.irreducible p) i

/-- **Monotonicity in the bound.** If `μ` and `μ'` have the same total and `∑ i, min k (μ' i) ≤ ∑ i,
min k (μ i)` for all `k`, that is, if `μ'` dominates `μ`, then `Gr_{≤μ}` is contained in `Gr_{≤μ'}`.
-/
theorem schubertWittLatticeSubfunctor_mono {μ' : Fin n → ℕ} (hsum : ∑ i, μ i = ∑ i, μ' i)
    (hmin : ∀ k, ∑ i, min k (μ' i) ≤ ∑ i, min k (μ i)) :
    schubertWittLatticeSubfunctor.{u} p n μ ≤ schubertWittLatticeSubfunctor p n μ' :=
  fun _ _ hΛ ↦ ⟨hΛ.1, fun _ _ _ _ φ ↦ (hΛ.2 φ).mono hsum hmin⟩

/-- The standard lattice is the only point of `Gr_{≤0}`. -/
@[simp]
theorem mem_schubertWittLatticeSubfunctor_zero_iff {Λ : (wittLatticeFunctor p n).obj A} :
    Λ ∈ (schubertWittLatticeSubfunctor p n 0).obj A ↔
      Λ = standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n) := by
  refine ⟨fun h ↦ eq_of_le_of_forall_perfectField h.1 fun K _ _ _ φ ↦ ?_, ?_⟩
  · rw [awayNatCastBaseChange_standard, hasQuotientTypeLE_zero_iff.mp (h.2 φ)]
  · rintro rfl
    exact ⟨le_rfl, fun K _ _ _ φ ↦ by
      rw [awayNatCastBaseChange_standard, hasQuotientTypeLE_zero_iff]⟩

/-- The lattice `diag(p^μ) W(A)ⁿ` lies in `Gr_{≤μ}`. -/
theorem diagonal_mem_schubertWittLatticeSubfunctor (μ : Fin n → ℕ)
    (A : (isReducedFpAlgebra.{u} p).FullSubcategory) :
    diagonal (fun i ↦ (μ i : ℤ)) (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 A.obj)) ∈
      (schubertWittLatticeSubfunctor p n μ).obj A := by
  refine ⟨diagonal_natCast_le_standard μ _, fun K _ _ _ φ ↦ ?_⟩
  rw [awayNatCastBaseChange_diagonal _ _ _ (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K))]
  exact hasQuotientTypeLE_diagonal (WittVector.irreducible p) _ μ

/-- **The bounded pieces have bounded poles.** Over a perfect ring `A`, if no part of `μ` exceeds
`m`, then every lattice `Λ` in `Gr_{≤μ}` satisfies `p ^ m W(A)ⁿ ⊆ Λ ⊆ W(A)ⁿ`, so it is bounded by `p
^ m`. -/
theorem schubertWittLatticeSubfunctor_obj_subset_bounded [PerfectRing A.obj p] {m : ℕ}
    (hm : ∀ i, μ i ≤ m) :
    (schubertWittLatticeSubfunctor p n μ).obj A ⊆ (boundedWittLatticeSubfunctor p n m).obj A := by
  intro Λ hΛ
  refine mem_boundedWittLatticeSubfunctor.mpr (isBoundedBy_iff.mpr
    ⟨(diagonal_const_natCast_le_iff m
      (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 A.obj))).mp ?_,
      fun v hv ↦ SMulMemClass.smul_mem _ (hΛ.1 hv)⟩)
  refine (le_iff_forall_perfectField (isReducedFpAlgebra_iff.mp A.property).2).mpr
    fun K _ _ _ φ ↦ ?_
  rw [awayNatCastBaseChange_diagonal _ _ _ (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)),
    diagonal_const_natCast_le_iff]
  refine (isBoundedBy_iff.mp ((hΛ.2 φ).isBoundedBy hm (Ideal.pow_mem_pow ?_ m))).1
  exact (mem_maximalIdeal _).mpr (WittVector.irreducible p).not_isUnit

section Cell

/-- **Exact type is preserved by base change.** If `Λ ⊆ W(A)^ι` is a lattice for which the `p`-adic
filtration of `W(A)^ι ⧸ Λ` is a Demazure filtration of type `μ`, then the base change of `Λ` along
`W(ψ)` has quotient type `μ` for every ring map `ψ` from `A` to a perfect field of characteristic
`p`. -/
theorem hasQuotientType_awayNatCastBaseChange_of_demazureFiltration {ι : Type*} [Fintype ι]
    {A : Type*} [CommRing A] [FaithfulSMul (𝕎 A) (Localization.Away (p : 𝕎 A))]
    {K : Type*} [Field K] [CharP K p] [PerfectRing K p] {μ : ι → ℕ}
    {Λ : ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A)) (ι → Localization.Away (p : 𝕎 A))}
    (hΛ : Λ ≤ standard (𝕎 A) (Localization.Away (p : 𝕎 A)) ι)
    (hF : ∃ F : (Ideal.span {(p : 𝕎 A)}).DemazureFiltration μ
      (RelQuotient (standard (𝕎 A) (Localization.Away (p : 𝕎 A)) ι) Λ),
        ∀ i, F.N i = Ideal.span {(p : 𝕎 A)} ^ i • ⊤) (ψ : A →+* K) :
    (Λ.awayNatCastBaseChange (WittVector.map ψ)).HasQuotientType μ := by
  let := (WittVector.map (p := p) ψ).toAlgebra
  have hΛK := awayNatCastBaseChange_mono (WittVector.map ψ) hΛ
  have e := relQuotientAwayNatCastBaseChangeEquiv (WittVector.map ψ) hΛ
  rw [awayNatCastBaseChange_standard] at hΛK e
  have hF' := WittVector.exists_forall_N_eq_pow_smul_top_baseChange hF K
  rw [← (WittVector.irreducible p).maximalIdeal_eq,
    Ideal.DemazureFiltration.exists_forall_N_eq_maximalIdeal_pow_smul_top_iff] at hF'
  exact hasQuotientType_iff.mpr ⟨hΛK, hF'.map e.symm.trans⟩

variable (p n) in
/-- **The locus `Gr_μ` of exact type in the Witt vector lattice functor.** For `μ : Fin n → ℕ`, the
subfunctor of lattices `Λ ⊆ W(A)ⁿ` such that, for every ring map `φ` from `A` to a perfect field `K`
of characteristic `p`, the quotient of `W(K)ⁿ` by the base change of `Λ` is
`∏ i, W(K) ⧸ p ^ μ i` (`TauCeti.ProjectiveLattice.HasQuotientType`). -/
noncomputable def schubertCellWittLatticeSubfunctor (μ : Fin n → ℕ) :
    Subfunctor (wittLatticeFunctor.{u} p n) where
  obj A := {Λ | Λ ≤ standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n) ∧
    ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A.obj →+* K),
      (Λ.awayNatCastBaseChange (WittVector.map φ)).HasQuotientType μ}
  map f Λ hΛ := by
    refine ⟨?_, fun K _ _ _ φ ↦ ?_⟩
    · rw [← awayNatCastBaseChange_standard (WittVector.map f.hom.hom)]
      exact awayNatCastBaseChange_mono _ hΛ.1
    · rw [wittLatticeFunctor_map_apply, ← awayNatCastBaseChange_comp, ← WittVector.map_comp]
      exact hΛ.2 (φ.comp f.hom.hom)

/-- A lattice lies in `Gr_μ` exactly when it is contained in the standard lattice and has quotient
type `μ` at every map to a perfect field. -/
theorem mem_schubertCellWittLatticeSubfunctor {Λ : (wittLatticeFunctor p n).obj A} :
    Λ ∈ (schubertCellWittLatticeSubfunctor p n μ).obj A ↔
      Λ ≤ standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n) ∧
        ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A.obj →+* K),
          (Λ.awayNatCastBaseChange (WittVector.map φ)).HasQuotientType μ :=
  Iff.rfl

/-- Over a perfect ring, a lattice lies in `Gr_μ` as soon as it has quotient type `μ` at every map
to a perfect field: it is then contained in the standard lattice. -/
theorem mem_schubertCellWittLatticeSubfunctor_iff_forall_perfectField [PerfectRing A.obj p]
    {Λ : (wittLatticeFunctor p n).obj A} :
    Λ ∈ (schubertCellWittLatticeSubfunctor p n μ).obj A ↔
      ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A.obj →+* K),
        (Λ.awayNatCastBaseChange (WittVector.map φ)).HasQuotientType μ :=
  and_iff_right_of_imp fun h ↦
    (mem_schubertWittLatticeSubfunctor_iff_forall_perfectField.mpr
      fun _ _ _ _ φ ↦ (h φ).hasQuotientTypeLE).1

/-- The standard lattice is the only point of `Gr_0`. -/
@[simp]
theorem mem_schubertCellWittLatticeSubfunctor_zero_iff {Λ : (wittLatticeFunctor p n).obj A} :
    Λ ∈ (schubertCellWittLatticeSubfunctor p n 0).obj A ↔
      Λ = standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n) := by
  rw [← mem_schubertWittLatticeSubfunctor_zero_iff, mem_schubertCellWittLatticeSubfunctor,
    mem_schubertWittLatticeSubfunctor]
  simp only [hasQuotientType_zero_iff, hasQuotientTypeLE_zero_iff]

/-- The locus `Gr_μ` is contained in the bounded piece `Gr_{≤μ}`. -/
theorem schubertCellWittLatticeSubfunctor_le (μ : Fin n → ℕ) :
    schubertCellWittLatticeSubfunctor.{u} p n μ ≤ schubertWittLatticeSubfunctor p n μ :=
  fun _ _ hΛ ↦ ⟨hΛ.1, fun _ _ _ _ φ ↦ (hΛ.2 φ).hasQuotientTypeLE⟩

/-- **Lattices whose `p`-adic filtration is a Demazure filtration lie in `Gr_μ`.** If `Λ ⊆ W(A)ⁿ` is
a lattice and the `p`-adic filtration of `W(A)ⁿ ⧸ Λ` is a Demazure filtration of type `μ` for the
ideal `(p)`, then `Λ` lies in `Gr_μ`. The ring `A` need not be perfect. -/
theorem mem_schubertCellWittLatticeSubfunctor_of_demazureFiltration
    {Λ : (wittLatticeFunctor p n).obj A}
    (hΛ : Λ ≤ standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n))
    (F : (Ideal.span {(p : 𝕎 A.obj)}).DemazureFiltration μ
      (RelQuotient (standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n)) Λ))
    (hF : ∀ i, F.N i = Ideal.span {(p : 𝕎 A.obj)} ^ i • ⊤) :
    Λ ∈ (schubertCellWittLatticeSubfunctor p n μ).obj A :=
  mem_schubertCellWittLatticeSubfunctor.mpr ⟨hΛ, fun _ _ _ _ φ ↦
    hasQuotientType_awayNatCastBaseChange_of_demazureFiltration hΛ ⟨F, hF⟩ φ⟩

/-- For `Λ` in `Gr_μ` and a map `φ` from `A` to a perfect field `K`, the base change of `W(A)ⁿ ⧸ Λ`
along `W(φ)` is `∏ i, W(K) ⧸ p ^ μ i`. -/
private theorem nonempty_linearEquiv_of_mem_schubertCellWittLatticeSubfunctor
    {Λ : (wittLatticeFunctor p n).obj A}
    (h : Λ ∈ (schubertCellWittLatticeSubfunctor p n μ).obj A) {K : Type u} [Field K] [CharP K p]
    [PerfectRing K p] (φ : A.obj →+* K) :
    letI := (WittVector.map (p := p) φ).toAlgebra
    Nonempty (𝕎 K ⊗[𝕎 A.obj]
      RelQuotient (standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n)) Λ ≃ₗ[𝕎 K]
        ∀ i, 𝕎 K ⧸ maximalIdeal (𝕎 K) ^ μ i) := by
  let := (WittVector.map (p := p) φ).toAlgebra
  have e := relQuotientAwayNatCastBaseChangeEquiv (WittVector.map φ) h.1
  rw [awayNatCastBaseChange_standard] at e
  exact (hasQuotientType_iff.mp (h.2 φ)).2.map e.trans

/-- **The filtration over `Gr_μ` is the `p`-adic one.** If `Λ` lies in `Gr_μ`, then every Demazure
filtration of type `μ` of `W(A)ⁿ ⧸ Λ` is its `p`-adic filtration. -/
theorem N_eq_pow_smul_top_of_mem_schubertCellWittLatticeSubfunctor
    {Λ : (wittLatticeFunctor p n).obj A}
    (h : Λ ∈ (schubertCellWittLatticeSubfunctor p n μ).obj A)
    (F : (Ideal.span {(p : 𝕎 A.obj)}).DemazureFiltration μ
      (RelQuotient (standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n)) Λ)) (i : ℕ) :
    F.N i = Ideal.span {(p : 𝕎 A.obj)} ^ i • ⊤ := by
  -- Test at a perfect field over each point of `Spec A`.
  choose K _ _ _ φ hφ using fun q : PrimeSpectrum A.obj ↦
    q.asIdeal.exists_ringHom_perfectField_ker_eq (isReducedFpAlgebra_iff.mp A.property).2
  let (q : PrimeSpectrum A.obj) := (WittVector.map (p := p) (φ q)).toAlgebra
  refine WittVector.N_eq_pow_smul_top_of_forall_baseChange F φ (fun _ ↦ rfl)
    (PrimeSpectrum.iUnion_range_comap_eq_univ φ fun q ↦ ⟨q, hφ q⟩) (fun q ↦ ?_) i
  rw [← (WittVector.irreducible p).maximalIdeal_eq,
    Ideal.DemazureFiltration.exists_forall_N_eq_maximalIdeal_pow_smul_top_iff]
  exact nonempty_linearEquiv_of_mem_schubertCellWittLatticeSubfunctor h (φ q)

/-- **Exact type over a perfect ring.** Over a perfect ring `A`, a lattice `Λ ⊆ W(A)ⁿ` lies in
`Gr_μ` exactly when the `p`-adic filtration of `W(A)ⁿ ⧸ Λ` is a Demazure filtration of type `μ`. In
that case the modules `p ^ i Q ⧸ p ^ (i + 1) Q`, for `Q = W(A)ⁿ ⧸ Λ`, are finite projective over
`W(A) ⧸ p` of rank `#{j | i < μ j}`. -/
theorem mem_schubertCellWittLatticeSubfunctor_iff_exists_demazureFiltration [PerfectRing A.obj p]
    {Λ : (wittLatticeFunctor p n).obj A} :
    Λ ∈ (schubertCellWittLatticeSubfunctor p n μ).obj A ↔
      Λ ≤ standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n) ∧
        ∃ F : (Ideal.span {(p : 𝕎 A.obj)}).DemazureFiltration μ
          (RelQuotient (standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n)) Λ),
            ∀ i, F.N i = Ideal.span {(p : 𝕎 A.obj)} ^ i • ⊤ := by
  refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun ⟨hΛ, F, hF⟩ ↦
    mem_schubertCellWittLatticeSubfunctor_of_demazureFiltration hΛ F hF⟩
  have hA := (isReducedFpAlgebra_iff.mp A.property).2
  rcases subsingleton_or_nontrivial A.obj with hs | hs
  · -- Over the zero ring every module is zero.
    have := Module.subsingleton (𝕎 A.obj)
      (RelQuotient (standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n)) Λ)
    exact ⟨.ofStableFiltration (fun _ _ ↦ Subsingleton.elim _ _) (fun _ ↦ inferInstance)
      (fun _ ↦ inferInstance) (fun _ 𝔭 ↦ isEmptyElim 𝔭), fun _ ↦ Subsingleton.elim _ _⟩
  have : CharP A.obj p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hA
  -- Test at a perfect field over each point of `Spec A`.
  choose K _ _ _ φ hφ using fun q : PrimeSpectrum A.obj ↦
    q.asIdeal.exists_ringHom_perfectField_ker_eq hA
  let (q : PrimeSpectrum A.obj) := (WittVector.map (p := p) (φ q)).toAlgebra
  exact (WittVector.exists_forall_N_eq_pow_smul_top_iff_forall_nonempty_linearEquiv φ
    (fun _ ↦ rfl) fun q ↦ ⟨q, hφ q⟩).mpr fun q ↦
      nonempty_linearEquiv_of_mem_schubertCellWittLatticeSubfunctor h (φ q)

/-- The points of `Gr_μ` over a perfect field `k` are the lattices `Λ ⊆ W(k)ⁿ` whose quotient has
type `μ`. -/
theorem mem_schubertCellWittLatticeSubfunctor_iff_hasQuotientType {k : Type u} [Field k]
    [CharP k p] [PerfectRing k p] (hk : isReducedFpAlgebra p (CommRingCat.of k))
    {Λ : (wittLatticeFunctor p n).obj ⟨CommRingCat.of k, hk⟩} :
    Λ ∈ (schubertCellWittLatticeSubfunctor p n μ).obj ⟨CommRingCat.of k, hk⟩ ↔
      ProjectiveLattice.HasQuotientType (R := 𝕎 k) μ Λ := by
  have : PerfectRing (CommRingCat.of k) p := inferInstanceAs (PerfectRing k p)
  rw [mem_schubertCellWittLatticeSubfunctor_iff_exists_demazureFiltration,
    hasQuotientType_iff_exists_demazureFiltration, (WittVector.irreducible p).maximalIdeal_eq]

/-- The lattice `diag(p^μ) W(A)ⁿ` lies in `Gr_μ`. -/
theorem diagonal_mem_schubertCellWittLatticeSubfunctor (μ : Fin n → ℕ)
    (A : (isReducedFpAlgebra.{u} p).FullSubcategory) :
    diagonal (fun i ↦ (μ i : ℤ)) (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 A.obj)) ∈
      (schubertCellWittLatticeSubfunctor p n μ).obj A := by
  refine ⟨diagonal_natCast_le_standard μ _, fun K _ _ _ φ ↦ ?_⟩
  rw [awayNatCastBaseChange_diagonal _ _ _ (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K))]
  exact hasQuotientType_diagonal (WittVector.irreducible p) _ μ

/-- **`Gr_μ` is open in `Gr_{≤μ}`.** For a lattice `Λ` in `Gr_{≤μ}` over a coefficient ring `A`
there is an ideal `J` of `A` such that a map `f : A → A'` of coefficient rings carries `Λ` into
`Gr_μ` exactly when the image of `J` generates the unit ideal of `A'`, that is, when
`Spec A' → Spec A` avoids the closed subset `V(J)`. The complement `V(J)` is the locus where the
type is at most some `ν` strictly below `μ`. -/
theorem exists_ideal_map_mem_schubertCellWittLatticeSubfunctor_iff
    {Λ : (wittLatticeFunctor p n).obj A}
    (hΛ : Λ ∈ (schubertWittLatticeSubfunctor p n μ).obj A) :
    ∃ J : Ideal A.obj, ∀ {A' : (isReducedFpAlgebra.{u} p).FullSubcategory} (f : A ⟶ A'),
      (wittLatticeFunctor p n).map f Λ ∈ (schubertCellWittLatticeSubfunctor p n μ).obj A' ↔
        J.map f.hom.hom = ⊤ := by
  obtain ⟨J, hJ⟩ := exists_ideal_hasWittRelativePosition_iff (fun i ↦ (μ i : ℤ))
    (standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n)) Λ
  refine ⟨J, fun {A'} f ↦ ?_⟩
  have hf : (wittLatticeFunctor p n).map f Λ ∈ (schubertWittLatticeSubfunctor p n μ).obj A' :=
    (schubertWittLatticeSubfunctor p n μ).map f hΛ
  rw [mem_schubertWittLatticeSubfunctor, wittLatticeFunctor_map_apply] at hf
  have h := hJ (isReducedFpAlgebra_iff.mp A'.property).2 f.hom.hom
  rw [awayNatCastBaseChange_standard, hasWittRelativePosition_standard_natCast_iff,
    hasWittRelativePositionLE_standard_natCast_iff] at h
  rw [mem_schubertCellWittLatticeSubfunctor, wittLatticeFunctor_map_apply,
    and_iff_right hf.1, h, and_iff_right hf.2]

section PerfectAlgebra

open _root_.CommAlgCat _root_.TauCeti.CommAlgCat

variable (p n μ) in
/-- **The bounded piece `Gr_{≤μ}` on perfect `k`-algebras.** A perfect `k`-algebra `S` in which
`p = 0` goes to the points over `S` of the Schubert bound of type `μ` in the Witt vector affine
Grassmannian, and a map of `k`-algebras to base change of lattices. -/
noncomputable abbrev perfectAlgebraSchubertWittLattice (k : Type v) [CommRing k] :
    PerfectFpAlgCat.{u} p k ⥤ Type u :=
  perfectForgetToRing p k ⋙ ObjectProperty.ιOfLE isPerfectFpAlgebra_le_isReducedFpAlgebra ⋙
    (schubertWittLatticeSubfunctor p n μ).toFunctor

/-- The functor of points of `Gr_{≤μ}` sends a morphism to base change of lattices along the induced
map of Witt vectors. -/
theorem coe_perfectAlgebraSchubertWittLattice_map {k : Type v} [CommRing k]
    {S T : PerfectFpAlgCat.{u} p k} (f : S ⟶ T)
    (Λ : (perfectAlgebraSchubertWittLattice p n μ k).obj S) :
    ((perfectAlgebraSchubertWittLattice p n μ k).map f Λ).val =
      awayNatCastBaseChange (WittVector.map (f.hom.hom : S.obj →+* T.obj)) Λ.val :=
  (rfl)

variable (p n μ) in
/-- **The Schubert cell on perfect `k`-algebras.** A perfect `k`-algebra `S` in which `p = 0` goes
to the points over `S` of the Schubert cell of type `μ` in the Witt vector affine Grassmannian, and
a map of `k`-algebras to base change of lattices. -/
noncomputable abbrev perfectAlgebraSchubertCellWittLattice (k : Type v) [CommRing k] :
    PerfectFpAlgCat.{u} p k ⥤ Type u :=
  perfectForgetToRing p k ⋙ ObjectProperty.ιOfLE isPerfectFpAlgebra_le_isReducedFpAlgebra ⋙
    (schubertCellWittLatticeSubfunctor p n μ).toFunctor

/-- The functor of points of the cell sends a morphism to base change of lattices along the induced
map of Witt vectors. -/
theorem coe_perfectAlgebraSchubertCellWittLattice_map {k : Type v} [CommRing k]
    {S T : PerfectFpAlgCat.{u} p k} (f : S ⟶ T)
    (Λ : (perfectAlgebraSchubertCellWittLattice p n μ k).obj S) :
    ((perfectAlgebraSchubertCellWittLattice p n μ k).map f Λ).val =
      awayNatCastBaseChange (WittVector.map (f.hom.hom : S.obj →+* T.obj)) Λ.val :=
  (rfl)

/-- **The functor of Witt vector lattices has closed diagonal.** For two lattices over a perfect
`k`-algebra `S` there is an ideal of `S` which a map `S ⟶ T` of perfect `k`-algebras kills exactly
when the base changes of the two lattices to `T` agree. -/
theorem exists_ideal_perfectAlgebraWittLatticeFunctor_map_eq_iff {k : Type v} [CommRing k]
    {S : PerfectFpAlgCat.{u} p k} (Λ Λ' : (perfectAlgebraWittLatticeFunctor p n k).obj S) :
    ∃ I : Ideal S.obj, ∀ {T : PerfectFpAlgCat.{u} p k} (φ : S ⟶ T),
      (perfectAlgebraWittLatticeFunctor p n k).map φ Λ =
        (perfectAlgebraWittLatticeFunctor p n k).map φ Λ' ↔
          I ≤ RingHom.ker (φ.hom.hom : S.obj →+* T.obj) :=
  ⟨wittIncidenceIdeal Λ Λ' ⊔ wittIncidenceIdeal Λ' Λ, fun {T} _ ↦
    (wittIncidenceIdeal_sup_le_ker_iff T.property.natCast_eq_zero _).symm⟩

/-- The functor of points of `Gr_{≤μ}` has closed diagonal, as a subfunctor of the functor of Witt
vector lattices. -/
theorem exists_ideal_perfectAlgebraSchubertWittLattice_map_eq_iff {k : Type v} [CommRing k]
    {S : PerfectFpAlgCat.{u} p k} (Λ Λ' : (perfectAlgebraSchubertWittLattice p n μ k).obj S) :
    ∃ I : Ideal S.obj, ∀ {T : PerfectFpAlgCat.{u} p k} (φ : S ⟶ T),
      (perfectAlgebraSchubertWittLattice p n μ k).map φ Λ =
        (perfectAlgebraSchubertWittLattice p n μ k).map φ Λ' ↔
          I ≤ RingHom.ker (φ.hom.hom : S.obj →+* T.obj) :=
  (exists_ideal_perfectAlgebraWittLatticeFunctor_map_eq_iff (k := k) Λ.val Λ'.val).imp
    fun _ hI _ φ ↦ Subtype.ext_iff.trans (hI φ)

end PerfectAlgebra

end Cell

end TauCeti.AffineGrassmannian
