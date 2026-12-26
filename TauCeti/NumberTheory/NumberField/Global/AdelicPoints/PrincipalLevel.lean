/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Points
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.NeatLevel.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
import TauCeti.Algebra.Algebra.Subalgebra.Lattice
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Topology
import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Topology
import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.MatrixComodule
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.PointAction
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.NeatLevel.OnePrime

/-!
# Principal levels of the finite adelic points of a group with an integral model

Let `R` be a Dedekind domain with fraction field `K`, let `G = Spec H` be an affine group over `K`,
and let `𝒢 = Spec A` be a model of `G` over `R`, that is, `A` is a Hopf algebra over `R` with an
isomorphism `e : K ⊗[R] A ≃ H` of bialgebras. Write `Ô` for the integral finite adeles. For an ideal
`N` of `R`, the **principal level** `K(N) ⊆ G(𝔸_f)` is

  `K(N) = {g ∈ 𝒢(Ô) : g ≡ 1 mod N Ô}`,

the kernel of the reduction `𝒢(Ô) → 𝒢(Ô ⧸ N Ô)`, viewed in `G(𝔸_f)`. For `N ≠ 0` the diagonal map
identifies `Ô ⧸ N Ô` with `R ⧸ N`, and `K(N)` is the kernel of the reduction `𝒢(Ô) → 𝒢(R ⧸ N)`.

If `A` is of finite type and `N ≠ 0`, then `K(N)` is open; if the rings of integers of the
completions are compact, it is compact. If a multiplicative matrix with entries in `A` generates `A`
together with the antipodes of its entries, that is, if it defines a closed embedding of `𝒢` in a
general linear group, then `K(N)` is neat as soon as `N ⊆ p ^ e R` for a prime number `p` with
`3 ≤ p ^ e`.

## Main declarations

* `TauCeti.IntegralModel.principalLevel`: the principal level `K(N)`, with the membership criterion
  `TauCeti.IntegralModel.mem_principalLevel_iff` by the values of a point.
* `TauCeti.IntegralModel.integralReduction`: the reduction `𝒢(Ô) → 𝒢(R ⧸ N)` for `N ≠ 0`, with
  `TauCeti.IntegralModel.map_ker_integralReduction`: its kernel is the principal level.
* `TauCeti.IntegralModel.isOpen_principalLevel`, `TauCeti.IntegralModel.isCompact_principalLevel`:
  principal levels are open and compact.
* `TauCeti.IntegralModel.exists_sub_counit_eq_mul_of_mem_principalLevel`: the values of an element
  of `K(N)` at one place.
* `TauCeti.IntegralModel.isNeatLevel_principalLevel`: principal levels of level divisible by a prime
  power `p ^ e ≥ 3` are neat.

## References

* K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, London Math. Soc.
  Monographs 36 (2013), Definition 1.4.1.8 and Remark 1.4.1.9.
* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §4.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing TauCeti.AdelicPoints TauCeti.HopfAlgebra
  WithConv
open scoped TensorProduct

namespace TauCeti.IntegralModel

section Defs

variable {R K A H : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [CommRing A] [HopfAlgebra R A] [Semiring H] [HopfAlgebra K H]
  (e : K ⊗[R] A ≃ₐc[K] H)

/-- The **principal level** `K(N) = {g ∈ 𝒢(Ô) : g ≡ 1 mod N Ô}` of an ideal `N` of `R`, for a model
`𝒢 = Spec A` over `R` of the affine group `G = Spec H` over `K`: the image in `G(𝔸_f)` of the
congruence subgroup of level `N Ô` of `𝒢(Ô)`. -/
noncomputable def principalLevel (N : Ideal R) : Subgroup (FiniteAdelicPoints R K H) :=
  (congruenceSubgroup R A (completedIdeal K N)).map
    (pointsMap e (integralAdeles R K))

/-- Unfolding lemma for `TauCeti.IntegralModel.principalLevel`. -/
theorem principalLevel_def (N : Ideal R) :
    principalLevel e N = (congruenceSubgroup R A (completedIdeal K N)).map
      (pointsMap e (integralAdeles R K)) :=
  (rfl)

/-- The integral point `x ∈ 𝒢(Ô)` lies in the principal level `K(N)` exactly when it lies in the
congruence subgroup of level `N Ô`. -/
@[simp]
theorem pointsMap_mem_principalLevel_iff {N : Ideal R}
    {x : WithConv (A →ₐ[R] integralAdeles R K)} :
    pointsMap e (integralAdeles R K) x ∈ principalLevel e N ↔
      x ∈ congruenceSubgroup R A (completedIdeal K N) := by
  rw [principalLevel_def,
    Subgroup.mem_map_iff_mem (pointsMap_injective e (integralAdeles R K))]

/-- **Membership in a principal level by values**: `g ∈ G(𝔸_f)` lies in `K(N)` exactly when
`g(a) - ε(a)` lies in `N Ô` for every `a` in the coordinate ring of the model. -/
theorem mem_principalLevel_iff {N : Ideal R} {g : FiniteAdelicPoints R K H} :
    g ∈ principalLevel e N ↔ ∀ a : A, ∃ c ∈ completedIdeal K N,
      g (e (1 ⊗ₜ[R] a)) - algebraMap R (FiniteAdeleRing R K) (Coalgebra.counit a) = c := by
  constructor
  · rintro ⟨x, hx, rfl⟩ a
    refine ⟨_, mem_congruenceSubgroup_iff.mp hx a, ?_⟩
    rw [pointsMap_apply_one_tmul, Subalgebra.coe_sub, Subalgebra.coe_algebraMap]
  · intro h
    have hg : g ∈ MonoidHom.mrange (pointsMap e (integralAdeles R K)) := by
      refine (mem_mrange_pointsMap_iff e _).mpr fun a ↦ ?_
      obtain ⟨c, -, hc⟩ := h a
      rw [sub_eq_iff_eq_add.mp hc]
      exact add_mem c.property ((integralAdeles R K).algebraMap_mem _)
    obtain ⟨x, rfl⟩ := hg
    rw [pointsMap_mem_principalLevel_iff, mem_congruenceSubgroup_iff]
    intro a
    obtain ⟨c, hc, hac⟩ := h a
    rw [pointsMap_apply_one_tmul] at hac
    convert hc
    exact Subtype.ext (by rw [Subalgebra.coe_sub, Subalgebra.coe_algebraMap, hac])

/-- The principal level grows with the ideal: `N ⊆ N'` implies `K(N) ⊆ K(N')`. -/
theorem principalLevel_mono : Monotone (principalLevel (R := R) (K := K) e) := fun _ _ h ↦
  Subgroup.map_mono (congruenceSubgroup_mono R A _ (completedIdeal_mono K h))

/-- The principal level of the unit ideal is the group `𝒢(Ô)` of integral points. -/
@[simp]
theorem principalLevel_top :
    principalLevel e (⊤ : Ideal R) = (pointsMap e (integralAdeles R K)).range := by
  rw [principalLevel_def, completedIdeal_top, congruenceSubgroup_top, MonoidHom.range_eq_map]

/-- Every principal level consists of integral points. -/
theorem principalLevel_le_range (N : Ideal R) :
    principalLevel e N ≤ (pointsMap e (integralAdeles R K)).range :=
  Subgroup.map_le_range _ _

/-- A principal level is normalised by the integral points: `x K(N) x⁻¹ = K(N)` for
`x ∈ 𝒢(Ô)`. -/
theorem conj_mem_principalLevel {N : Ideal R} {g : FiniteAdelicPoints R K H}
    (hg : g ∈ principalLevel e N) (x : WithConv (A →ₐ[R] integralAdeles R K)) :
    pointsMap e (integralAdeles R K) x * g *
      (pointsMap e (integralAdeles R K) x)⁻¹ ∈ principalLevel e N := by
  obtain ⟨y, hy, rfl⟩ := hg
  rw [← map_inv, ← map_mul, ← map_mul, pointsMap_mem_principalLevel_iff]
  exact (congruenceSubgroup_normal _).conj_mem y hy x

/-- **Congruences at one place.** If `N ⊆ c R` and `g ∈ K(N)`, then at every place `v` and for every
`a` in the coordinate ring of the model, `g(a) - ε(a)` is a multiple of `c` in `𝒪_v`. -/
theorem exists_sub_counit_eq_mul_of_mem_principalLevel {N : Ideal R} {c : R}
    (hN : N ≤ Ideal.span {c}) {g : FiniteAdelicPoints R K H} (hg : g ∈ principalLevel e N)
    (v : HeightOneSpectrum R) (a : A) :
    ∃ y : v.adicCompletionIntegers K, finiteLocalProjection R K H v g (e (1 ⊗ₜ[R] a)) -
      algebraMap R (v.adicCompletion K) (Coalgebra.counit a) =
        algebraMap R (v.adicCompletion K) c * y := by
  obtain ⟨x, hx, hxa⟩ := (mem_principalLevel_iff e).mp hg a
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp
    ((completedIdeal_mono K hN).trans_eq (completedIdeal_span_singleton (K := K) c) hx)
  have hR (r : R) :
      algebraMap R (FiniteAdeleRing R K) r v = algebraMap R (v.adicCompletion K) r := by
    rw [IsScalarTower.algebraMap_apply R K (FiniteAdeleRing R K), algebraMap_apply_eq_algebraMap,
      ← IsScalarTower.algebraMap_apply]
  refine ⟨⟨(y : FiniteAdeleRing R K) v, mem_integralAdeles.mp y.property v⟩, ?_⟩
  simpa [mul_comm, hR] using congrArg (fun z : FiniteAdeleRing R K ↦ z v) hxa

/-! ### Reduction of integral points -/

variable (K A) in
/-- **Reduction of integral points modulo `N`**: the homomorphism `𝒢(Ô) → 𝒢(R ⧸ N)`, for a nonzero
ideal `N` of `R`. -/
noncomputable def integralReduction {N : Ideal R} (hN : N ≠ ⊥) :
    WithConv (A →ₐ[R] integralAdeles R K) →* WithConv (A →ₐ[R] R ⧸ N) :=
  AlgHom.mapValue (integralAdelesToQuotientₐ K hN)

/-- The reduction of an integral point `x` takes the value `x(a) mod N` at `a`. -/
@[simp]
theorem integralReduction_apply {N : Ideal R} (hN : N ≠ ⊥)
    (x : WithConv (A →ₐ[R] integralAdeles R K)) (a : A) :
    integralReduction K A hN x a = integralAdelesToQuotient K hN (x a) := by
  simp [integralReduction]

/-- The kernel of the reduction `𝒢(Ô) → 𝒢(R ⧸ N)` is the congruence subgroup of level `N Ô`. -/
theorem ker_integralReduction {N : Ideal R} (hN : N ≠ ⊥) :
    (integralReduction K A hN).ker = congruenceSubgroup R A (completedIdeal K N) := by
  rw [integralReduction, ker_mapValue_eq_congruenceSubgroup]
  congr 1
  rw [← ker_integralAdelesToQuotient hN]
  ext x
  rw [RingHom.mem_ker, RingHom.mem_ker, RingHom.coe_coe, integralAdelesToQuotientₐ_apply]

/-- **The principal level is the kernel of reduction**: for `N ≠ 0`, the subgroup `K(N)` of
`G(𝔸_f)` is the image of the kernel of `𝒢(Ô) → 𝒢(R ⧸ N)`. -/
theorem map_ker_integralReduction {N : Ideal R} (hN : N ≠ ⊥) :
    (integralReduction K A hN).ker.map (pointsMap e (integralAdeles R K)) =
      principalLevel e N := by
  rw [ker_integralReduction, principalLevel_def]

/-! ### Topology -/

/-- **Principal levels are open.** If the coordinate ring of the model is of finite type and
`N ≠ 0`, then `K(N)` is open in `G(𝔸_f)`. -/
theorem isOpen_principalLevel [Algebra.FiniteType R A] {N : Ideal R} (hN : N ≠ ⊥) :
    IsOpen (principalLevel e N : Set (FiniteAdelicPoints R K H)) := by
  rw [principalLevel_def, Subgroup.coe_map]
  have hemb : Topology.IsOpenEmbedding (pointsMap e (integralAdeles R K)) :=
    ⟨isEmbedding_pointsMap e _,
      isOpen_range_pointsMap e _ (isOpen_integralAdeles R K)⟩
  exact hemb.isOpenMap _ (isOpen_congruenceSubgroup (isOpen_completedIdeal K hN))

/-- **Principal levels are compact.** If the rings of integers of the completions of `K` are
compact, for instance for a number field `K`, and the coordinate ring of the model is of finite
type, then `K(N)` is compact for `N ≠ 0`. -/
theorem isCompact_principalLevel [Algebra.FiniteType R A]
    [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)] {N : Ideal R}
    (hN : N ≠ ⊥) : IsCompact (principalLevel e N : Set (FiniteAdelicPoints R K H)) := by
  rw [principalLevel_def, Subgroup.coe_map]
  have hopen : IsOpen (congruenceSubgroup R A (completedIdeal K N) :
      Set (WithConv (A →ₐ[R] integralAdeles R K))) :=
    isOpen_congruenceSubgroup (isOpen_completedIdeal K hN)
  exact (Subgroup.isClosed_of_isOpen _ hopen).isCompact.image
    (isEmbedding_pointsMap e _).continuous

end Defs

/-! ### Neatness -/

section Neat

universe u

variable {R A : Type*} {K H : Type u} [CommRing R] [Field K] [Algebra R K] [CommRing A]
  [HopfAlgebra R A] [CommRing H] [HopfAlgebra K H] (e : K ⊗[R] A ≃ₐc[K] H)

/-- The entries of a matrix over the coordinate ring of a model, read in the generic fibre, are
multiplicative when the matrix is. -/
private theorem comul_entry {ι : Type*} [Fintype ι] {Y : Matrix ι ι A}
    (hY : ∀ i j, Coalgebra.comul (R := R) (Y i j) = ∑ k, Y i k ⊗ₜ[R] Y k j) (i j : ι) :
    Coalgebra.comul (R := K) (e (1 ⊗ₜ[R] Y i j)) =
      ∑ k, e (1 ⊗ₜ[R] Y i k) ⊗ₜ[K] e (1 ⊗ₜ[R] Y k j) := by
  rw [← CoalgHomClass.map_comp_comul_apply, TensorProduct.comul_tmul, hY]
  simp [TensorProduct.tmul_sum]

/-- The counit of the generic fibre on the image of the coordinate ring of a model. -/
private theorem counit_entry (a : A) :
    Coalgebra.counit (R := K) (e (1 ⊗ₜ[R] a)) = algebraMap R K (Coalgebra.counit a) := by
  rw [CoalgHomClass.counit_comp_apply, TensorProduct.counit_tmul]
  simp [Algebra.smul_def]

/-- If the entries of a matrix over the coordinate ring of a model and their antipodes generate it,
the same holds in the generic fibre. -/
private theorem adjoin_entry {ι : Type*} {Y : Matrix ι ι A}
    (hgen : Algebra.adjoin R (Set.range (fun q : ι × ι ↦ Y q.1 q.2) ∪
      Set.range (fun q : ι × ι ↦ HopfAlgebra.antipode R (Y q.1 q.2))) = ⊤) :
    Algebra.adjoin K (Set.range (fun q : ι × ι ↦ e (1 ⊗ₜ[R] Y q.1 q.2)) ∪
      Set.range (fun q : ι × ι ↦ HopfAlgebra.antipode K (e (1 ⊗ₜ[R] Y q.1 q.2)))) = ⊤ := by
  have h := Algebra.adjoin_image_eq_range (e : K ⊗[R] A →ₐ[K] H)
    (Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := K) _ hgen)
  rw [(AlgHom.range_eq_top _).mpr e.surjective, Set.image_union, Set.image_union,
    ← Set.range_comp, ← Set.range_comp, ← Set.range_comp, ← Set.range_comp] at h
  rw [← h]
  congr 3
  funext q
  -- the antipode of the scalar extension `K ⊗[R] A` is `1 ⊗ S`
  rw [← BialgHomClass.map_antipode]
  simp

/-- A level is neat if it is congruent to the identity modulo `p ^ m`, for a prime number `p` with
`3 ≤ p ^ m`, on the entries of a multiplicative matrix that generate the coordinate ring together
with their antipodes. -/
private theorem isNeatLevel_of_entry [IsDedekindDomain R] [IsFractionRing R K] (L : Type*)
    [Field L] [Algebra K L] {ι : Type} [Fintype ι] [DecidableEq ι] (Z : Matrix ι ι H)
    (hcomul : ∀ i j, Coalgebra.comul (R := K) (Z i j) = ∑ k, Z i k ⊗ₜ[K] Z k j)
    (hcounit : ∀ i j, Coalgebra.counit (R := K) (Z i j) = if i = j then 1 else 0)
    (hgen : Algebra.adjoin K (Set.range (fun q : ι × ι ↦ Z q.1 q.2) ∪
      Set.range (fun q : ι × ι ↦ HopfAlgebra.antipode K (Z q.1 q.2))) = ⊤)
    {v : HeightOneSpectrum R} {p m : ℕ} (hp : p.Prime) (hpv : (p : R) ∈ v.asIdeal)
    (hpK : (p : K) ≠ 0) (hm : 3 ≤ p ^ m) {U : Subgroup (FiniteAdelicPoints R K H)}
    (hU : ∀ g ∈ U, ∀ i j, ∃ y : v.adicCompletionIntegers K,
      finiteLocalProjection R K H v g (Z i j) - (1 : Matrix ι ι (v.adicCompletion K)) i j =
        (p : v.adicCompletion K) ^ m * y) :
    IsNeatLevel L U := by
  have hZ₁ := (Comodule.map_comul_iff K Z).mpr hcomul
  have hZ₂ := Comodule.counit_basisFun_of_map_counit K Z ((Comodule.map_counit_iff K Z).mpr hcounit)
  let _ : Comodule K H (ι → K) := Comodule.matrixComodule K Z hZ₁ hZ₂
  have hfaith : Comodule.IsFaithful (k := K) (H := H) (V := ι → K) :=
    Comodule.isFaithful_matrixComodule Z hZ₁ hZ₂ hgen
  refine isNeatLevel_of_forall_toMatrix_sub_one L (M := FGComoduleCat.of (R := K) (C := H) (ι → K))
    hfaith hp hpv hpK hm ((Pi.basisFun K ι).baseChange (v.adicCompletion K)) fun g hg i j ↦ ?_
  obtain ⟨y, hy⟩ := hU g hg i j
  refine ⟨y, .trans (congrArg (· - _) ?_) hy⟩
  have h := congrFun (congrFun (Comodule.toMatrix_endOfPoint (Pi.basisFun K ι)
    (finiteLocalProjection R K H v g).ofConv) i) j
  rw [Comodule.coefficientMatrix_matrixComodule K Z hZ₁ hZ₂] at h
  exact h

/-- **Principal levels are neat.** Let `Y` be a multiplicative square matrix over the coordinate
ring `A` of the model whose entries generate `A` together with their antipodes, so that `Y` defines
a closed embedding of the model in a general linear group. If `N ⊆ p ^ m R` for a prime number `p`
which is nonzero in `K` and lies in some maximal ideal `v` of `R`, and `3 ≤ p ^ m`, then the
principal level `K(N)` is neat over every field `L` over `K`. -/
theorem isNeatLevel_principalLevel [IsDedekindDomain R] [IsFractionRing R K] (L : Type*)
    [Field L] [Algebra K L] {ι : Type} [Fintype ι] [DecidableEq ι] {Y : Matrix ι ι A}
    (hcomul : ∀ i j, Coalgebra.comul (R := R) (Y i j) = ∑ k, Y i k ⊗ₜ[R] Y k j)
    (hcounit : ∀ i j, Coalgebra.counit (R := R) (Y i j) = if i = j then 1 else 0)
    (hgen : Algebra.adjoin R (Set.range (fun q : ι × ι ↦ Y q.1 q.2) ∪
      Set.range (fun q : ι × ι ↦ HopfAlgebra.antipode R (Y q.1 q.2))) = ⊤)
    {v : HeightOneSpectrum R} {p m : ℕ} (hp : p.Prime) (hpv : (p : R) ∈ v.asIdeal)
    (hpK : (p : K) ≠ 0) (hm : 3 ≤ p ^ m) {N : Ideal R}
    (hN : N ≤ Ideal.span {((p ^ m : ℕ) : R)}) :
    IsNeatLevel L (principalLevel e N) := by
  refine isNeatLevel_of_entry L (Matrix.of fun i j ↦ e (1 ⊗ₜ[R] Y i j)) (comul_entry e hcomul)
    (fun i j ↦ ?_) (adjoin_entry e hgen) hp hpv hpK hm fun g hg i j ↦ ?_
  · refine (counit_entry e (Y i j)).trans ?_
    rw [hcounit]
    split_ifs <;> simp
  · obtain ⟨y, hy⟩ := exists_sub_counit_eq_mul_of_mem_principalLevel e hN hg v (Y i j)
    refine ⟨y, .trans (congrArg (_ - ·) ?_) (hy.trans (by simp))⟩
    rw [hcounit, Matrix.one_apply]
    split_ifs <;> simp

end Neat

end TauCeti.IntegralModel
