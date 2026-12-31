/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.FieldIntersection
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Spherical
import TauCeti.RingTheory.AffineGrassmannian.Lattice.IwahoriChain.SimpleReflection
import TauCeti.RingTheory.WittVector.FractionRing

/-!
# Affine Deligne–Lusztig loci of `GL_n` in the Witt vector affine flag variety

Let `k` be a commutative ring, `p` a prime, `σ = φ ^ r` a power of the Witt vector Frobenius and
`b ∈ GL_n(W(k)[1/p])`. The points of the affine flag variety of `GL_n` over a perfect `k`-algebra
`S` of characteristic `p` are the tuples `Λ = (Λ_i)` of `W(S)`-lattices in `W(S)[1/p]ⁿ` which are a
translate `g L` of the standard chain `L` at every perfect field point of `S`
(`TauCeti.AffineGrassmannian.wittFlags`).

For an element `w = (a, τ)` of the Iwahori–Weyl group `ℤⁿ ⋊ S_n`, with lift
`m_w = diag(p ^ (-a)) τ` to a monomial matrix, the affine Deligne–Lusztig locus `X_w(b)` consists of
the `Λ` such that `Λ` and `bσ(Λ)` are in relative position `w` at every perfect field point of `S`.
So it is the pullback of the locus of pairs of flags in relative position `w` along the graph of the
map `bσ`. Its points over a perfect field `K` are the cosets `g I` with `g⁻¹ b σ(g) ∈ I m_w I`,
where `I` is the Iwahori subgroup of `GL_n(W(K))`.

The relative position of two flags over a perfect field is determined by the relative positions of
the pairs of their members. This expresses `X_w(b)` by finitely many conditions on relative
positions of lattices, and shows that it is locally closed in the affine flag variety.

## Main definitions

* `TauCeti.ADLV.wittIwahoriLocus`: the locus `X_w(b)`, as a subfunctor of the product of `n` copies
  of the affine Grassmannian.

## Main results

* `TauCeti.ADLV.mem_wittIwahoriLocus_iff_forall_hasChainPosition`: `Λ` lies in `X_w(b)` exactly
  when `Λ` and `bσ(Λ)` are in relative position `w` at every perfect field point;
  `TauCeti.ADLV.mem_wittIwahoriLocus_iff_of_isField` is the version over a perfect field.
* `TauCeti.ADLV.mem_wittIwahoriLocus`: membership in `X_w(b)` in terms of the relative positions of
  the members of `Λ` and `bσ(Λ)`.
* `TauCeti.ADLV.hasChainPosition_wittFrobeniusTwist_iff`: over a perfect ring, `Λ ↦ bσ(Λ)` preserves
  and reflects the relative position of two chains.
* `TauCeti.ProjectiveLattice.HasChainPosition.existsUnique_wittFrobeniusTwist_mul_swap`: the
  reduction of Deligne and Lusztig for one flag over a perfect field.
* `TauCeti.ADLV.smul_standardChain_mem_wittIwahoriLocus_iff`: on perfect field points, `g L` lies in
  `X_w(b)` if and only if the coset of `g` is an affine Deligne–Lusztig point
  `g⁻¹ b σ(g) ∈ I m_w I`, comparing with `TauCeti.ADLV.affineDeligneLusztigPoints`.
  In particular it does if `g⁻¹ b σ(g) ∈ I m_w`
  (`TauCeti.ADLV.smul_standardChain_mem_wittIwahoriLocus_of_twistedConjugate_eq_mul`).
* `TauCeti.ADLV.wittIwahoriLocus_toFunctor_map_smul_standardChain`: the base change of the point
  `g L` of `X_w(b)`.
* `TauCeti.ADLV.mapsTo_wittFrobeniusGL_iwahori` and `TauCeti.ADLV.mapsTo_wittMapGL_iwahori`:
  Frobenius and base change preserve the Iwahori subgroups;
  `TauCeti.ADLV.mapsTo_wittMapGL_leviSubgroup_inf_iwahori` is the version for the intersection with
  a Levi subgroup.
* `TauCeti.ADLV.exists_ideals_map_mem_wittIwahoriLocus_iff`: `X_w(b)` is locally closed in the
  affine flag variety: membership of the base change of a flag along `S → T` is cut out by the
  vanishing of an ideal of `S` and the non-vanishing of another one.
* `TauCeti.ADLV.preservesFieldIntersections_wittIwahoriLocus`: two points of `X_w(b)` over perfect
  subfields of a perfect field which agree over that field come from their intersection.
* `TauCeti.ADLV.eq_of_mem_wittIwahoriLocus`: over a nonzero ring, the loci `X_w(b)` for different
  `w` are disjoint.
* `TauCeti.ADLV.iUnion_wittIwahoriLocus_obj_field`: over a perfect field, the loci `X_w(b)` cover
  the affine flag variety.
* `TauCeti.ADLV.wittIwahoriLocus_le_preimage_wittSphericalLocus`: the map `Λ ↦ Λ_i` sends `X_w(b)`
  to the spherical locus of the relative position of `L_i` and `m_w L_i`.
* `TauCeti.ADLV.preimage_wittIwahoriLocus_twistedConj`: changing `b` within its `σ`-conjugacy class
  translates the loci.

## References

* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), Definition 1.1.
* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §3.1.1.
-/

public section

open CategoryTheory Equiv IsLocalRing Matrix TauCeti.FunctorOfPoints.Perfect

namespace TauCeti.ADLV

open AffineGrassmannian GeneralLinear ProjectiveLattice

universe v w u

variable {p : ℕ} [Fact p.Prime]

local notation "𝕎" => WittVector p

section Twist

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {A : Type*} [CommRing A]

/-- The Frobenius twist `Λ ↦ bσ(Λ)` preserves translates of the standard chain. -/
theorem _root_.TauCeti.ProjectiveLattice.IsStandardChain.wittFrobeniusTwist
    [FaithfulSMul (𝕎 A) (Localization.Away (p : 𝕎 A))]
    {hA : IsUnit (algebraMap (𝕎 A) (Localization.Away (p : 𝕎 A)) p)}
    {Λ : ι → ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A))
      (ι → Localization.Away (p : 𝕎 A))}
    (hΛ : IsStandardChain hA Λ) (r : ℕ) (b : GL ι (Localization.Away (p : 𝕎 A))) :
    IsStandardChain hA fun i ↦ wittFrobeniusTwist r b (Λ i) := by
  simpa only [wittFrobeniusTwist_def, isStandardChain_smul_iff] using
    hΛ.awayNatCastBaseChange ((WittVector.frobenius : 𝕎 A →+* 𝕎 A) ^ r) hA

/-- The Frobenius twist `Λ ↦ bσ(Λ)` preserves the relative position of two chains. -/
theorem _root_.TauCeti.ProjectiveLattice.HasChainPosition.wittFrobeniusTwist
    [FaithfulSMul (𝕎 A) (Localization.Away (p : 𝕎 A))]
    {hA : IsUnit (algebraMap (𝕎 A) (Localization.Away (p : 𝕎 A)) p)}
    {w : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι}
    {Λ Λ' : ι → ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A))
      (ι → Localization.Away (p : 𝕎 A))}
    (h : HasChainPosition hA w Λ Λ') (r : ℕ) (b : GL ι (Localization.Away (p : 𝕎 A))) :
    HasChainPosition hA w (fun i ↦ wittFrobeniusTwist r b (Λ i))
      fun i ↦ wittFrobeniusTwist r b (Λ' i) := by
  simpa only [wittFrobeniusTwist_def, hasChainPosition_smul_iff] using
    h.awayNatCastBaseChange ((WittVector.frobenius : 𝕎 A →+* 𝕎 A) ^ r) hA

/-- Over a perfect ring, the Frobenius twist `Λ ↦ bσ(Λ)` does not change whether two chains are in
relative position `w`. -/
@[simp]
theorem hasChainPosition_wittFrobeniusTwist_iff [CharP A p] [PerfectRing A p]
    [FaithfulSMul (𝕎 A) (Localization.Away (p : 𝕎 A))]
    {hA : IsUnit (algebraMap (𝕎 A) (Localization.Away (p : 𝕎 A)) p)}
    {w : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι}
    {Λ Λ' : ι → ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A))
      (ι → Localization.Away (p : 𝕎 A))} (r : ℕ) (b : GL ι (Localization.Away (p : 𝕎 A))) :
    HasChainPosition hA w (fun i ↦ wittFrobeniusTwist r b (Λ i))
      (fun i ↦ wittFrobeniusTwist r b (Λ' i)) ↔ HasChainPosition hA w Λ Λ' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.wittFrobeniusTwist r b⟩
  -- Undo the Frobenius by the base change along its inverse.
  let σ : 𝕎 A ≃+* 𝕎 A := .ofBijective ((WittVector.frobenius : 𝕎 A →+* 𝕎 A) ^ r) <| by
    rw [RingHom.coe_pow]
    exact (WittVector.frobenius_bijective p A).iterate r
  have hσ (M : ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A)) (ι → Localization.Away
      (p : 𝕎 A))) : (M.awayNatCastBaseChange ((WittVector.frobenius : 𝕎 A →+* 𝕎 A) ^ r)
        ).awayNatCastBaseChange (σ.symm : 𝕎 A →+* 𝕎 A) = M := by
    rw [← awayNatCastBaseChange_comp]
    exact (congrArg (M.awayNatCastBaseChange ·) σ.symm_comp).trans (awayNatCastBaseChange_id _)
  simp only [wittFrobeniusTwist_def, hasChainPosition_smul_iff] at h
  simpa only [hσ] using h.awayNatCastBaseChange (σ.symm : 𝕎 A →+* 𝕎 A) hA

/-- **The Deligne–Lusztig reduction of a flag** over a perfect field `K`. Let `s` be the
transposition of two adjacent indices. If `Φ` and `bσ(Λ')` are in relative position `v` with
`ℓ(v s) < ℓ(v)`, then for exactly one `Λ` in relative position `s` to `Λ'`, the chains `Φ` and
`bσ(Λ)` are in relative position `v s`. -/
theorem _root_.TauCeti.ProjectiveLattice.HasChainPosition.existsUnique_wittFrobeniusTwist_mul_swap
    {n : ℕ} [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component]
    {K : Type*} [Field K] [CharP K p] [PerfectRing K p] {r : ℕ}
    {b : GL (Fin (n + 1)) (Localization.Away (p : 𝕎 K))}
    {v : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))} {k : Fin n}
    {Φ Λ' : Fin (n + 1) → ProjectiveLattice (𝕎 K) (Localization.Away (p : 𝕎 K))
      (Fin (n + 1) → Localization.Away (p : 𝕎 K))}
    (h : HasChainPosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) v Φ
      fun i ↦ wittFrobeniusTwist r b (Λ' i))
    (hv : (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (v * .inr (swap k.castSucc k.succ))) <
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) v)) :
    ∃! Λ, HasChainPosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K))
        (.inr (swap k.castSucc k.succ)) Λ' Λ ∧
      HasChainPosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K))
        (v * .inr (swap k.castSucc k.succ)) Φ
        fun i ↦ wittFrobeniusTwist r b (Λ i) := by
  have hbij := wittFrobeniusTwist_bijective (CharP.cast_eq_zero K p) r b
  obtain ⟨M, ⟨hsM, hM⟩, hu⟩ := h.existsUnique_mul_swap (WittVector.irreducible p) hv
  choose Λ hΛ using fun i ↦ hbij.2 (M i)
  obtain rfl := funext hΛ
  exact ⟨Λ, ⟨(hasChainPosition_wittFrobeniusTwist_iff r b).1 hsM, hM⟩, fun Λ₁ h₁ ↦ funext fun i ↦
    hbij.1 (congrFun (hu _ ⟨h₁.1.wittFrobeniusTwist r b, h₁.2⟩) i)⟩

/-- Over a perfect field `K`, the Frobenius `σ` preserves the Iwahori subgroup of `GL_ι(W(K))`. -/
theorem mapsTo_wittFrobeniusGL_iwahori {K : Type*} [Field K] [CharP K p] [PerfectRing K p] (r : ℕ) :
    Set.MapsTo (wittFrobeniusGL p ι r K)
      ((iwahori ι (𝕎 K)).map
        (GeneralLinearGroup.map (algebraMap (𝕎 K) (Localization.Away (p : 𝕎 K)))))
      ((iwahori ι (𝕎 K)).map
        (GeneralLinearGroup.map (algebraMap (𝕎 K) (Localization.Away (p : 𝕎 K))))) := by
  have hφ : Function.Surjective ((WittVector.frobenius : 𝕎 K →+* 𝕎 K) ^ r : 𝕎 K →+* 𝕎 K) := by
    rw [RingHom.coe_pow]
    exact (WittVector.frobenius_bijective p K).surjective.iterate r
  have h := map_map_algebraMap_iwahori_of_surjective (m := ι) (K := Localization.Away (p : 𝕎 K))
    (L := Localization.Away (p : 𝕎 K)) (Localization.awayNatCastMap_algebraMap p _) hφ
  intro x hx
  have hσ : wittFrobeniusGL p ι r K x = GeneralLinearGroup.map
      (Localization.awayNatCastMap p ((WittVector.frobenius : 𝕎 K →+* 𝕎 K) ^ r)) x := by
    ext i j
    rw [wittFrobeniusGL_apply, GeneralLinearGroup.map_apply]
  rw [hσ]
  exact h.le (Subgroup.mem_map_of_mem _ hx)

/-- Base change along an extension `K → N` of perfect fields maps the Iwahori subgroup of
`GL_ι(W(K))` into that of `GL_ι(W(N))`. -/
theorem mapsTo_wittMapGL_iwahori {K : Type*} (N : Type*) [Field K] [CharP K p] [PerfectRing K p]
    [Field N] [CharP N p] [PerfectRing N p] [Algebra K N] :
    Set.MapsTo (wittMapGL (p := p) (ι := ι) (k := K) N)
      ((iwahori ι (𝕎 K)).map
        (GeneralLinearGroup.map (algebraMap (𝕎 K) (Localization.Away (p : 𝕎 K)))))
      ((iwahori ι (𝕎 N)).map
        (GeneralLinearGroup.map (algebraMap (𝕎 N) (Localization.Away (p : 𝕎 N))))) := by
  rintro _ ⟨g, hg, rfl⟩
  refine ⟨GeneralLinearGroup.map (WittVector.map (algebraMap K N)) g, ?_, ?_⟩
  · refine mem_upperTriangularCongruenceSubgroup_iff.2 fun i j hij ↦ ?_
    have := mem_upperTriangularCongruenceSubgroup_iff.1 hg hij
    rw [(WittVector.irreducible p).maximalIdeal_eq, Ideal.mem_span_singleton] at this ⊢
    simpa using map_dvd (WittVector.map (algebraMap K N)) this
  · ext i j
    simp

/-- Base change along an extension `K → N` of perfect fields maps the intersection of the Iwahori
subgroup of `GL_ι(W(K))` with the Levi subgroup of a labelling `ν` of the indices into the same
intersection over `N`. -/
theorem mapsTo_wittMapGL_leviSubgroup_inf_iwahori {α K : Type*} (N : Type*) [Field K] [CharP K p]
    [PerfectRing K p] [Field N] [CharP N p] [PerfectRing N p] [Algebra K N] (ν : ι → α) :
    Set.MapsTo (wittMapGL (p := p) (ι := ι) (k := K) N)
      (leviSubgroup ν (Localization.Away (p : 𝕎 K)) ⊓ (iwahori ι (𝕎 K)).map
        (GeneralLinearGroup.map (algebraMap (𝕎 K) (Localization.Away (p : 𝕎 K)))) :
          Subgroup (GL ι (Localization.Away (p : 𝕎 K))))
      (leviSubgroup ν (Localization.Away (p : 𝕎 N)) ⊓ (iwahori ι (𝕎 N)).map
        (GeneralLinearGroup.map (algebraMap (𝕎 N) (Localization.Away (p : 𝕎 N)))) :
          Subgroup (GL ι (Localization.Away (p : 𝕎 N)))) := fun g hg ↦ by
  refine Subgroup.mem_inf.2 ⟨?_, mapsTo_wittMapGL_iwahori N hg.2⟩
  rw [wittMapGL_def]
  exact map_mem_leviSubgroup _ hg.1

end Twist

variable {k : Type u} [CommRing k] {n r : ℕ}
  {b : GL (Fin n) (Localization.Away (p : WittVector p k))}
  {w w' : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)}
  {S : (CommAlgCat.isPerfectFpAlgebra.{w} (R := k) p).FullSubcategory}

/-- The Frobenius twist of a tuple `Λ` of lattices has the entries `bσ(Λ i)`. -/
theorem piMap_wittFrobeniusTwistHom_app_apply
    (Λ : (FunctorToTypes.pi fun _ : Fin n ↦ perfectAlgebraWittLatticeFunctor p n k).obj S) :
    (FunctorToTypes.piMap fun _ : Fin n ↦ wittFrobeniusTwistHom r b).app S Λ =
      fun i ↦ wittFrobeniusTwist r (wittMapGL S.obj b) (Λ i) :=
  funext fun i ↦ (FunctorToTypes.piMap_app_apply _ Λ i).trans (wittFrobeniusTwistHom_app_apply _)

variable (r b w) in
/-- **The affine Deligne–Lusztig locus `X_w(b)` at Iwahori level**: the points `Λ` of the affine
flag variety such that the flags `Λ` and `bσ(Λ)` are in relative position `w` at every perfect field
point. -/
noncomputable def wittIwahoriLocus :
    Subfunctor (FunctorToTypes.pi fun _ : Fin n ↦ perfectAlgebraWittLatticeFunctor.{u, w} p n k) :=
  wittChainPositionLocus w (𝟙 _) (FunctorToTypes.piMap fun _ ↦ wittFrobeniusTwistHom r b)

/-- `X_w(b)` is the locus where the identity and `bσ` are in relative position `w`. -/
theorem wittIwahoriLocus_def : wittIwahoriLocus.{w} r b w =
    wittChainPositionLocus w (𝟙 _) (FunctorToTypes.piMap fun _ ↦ wittFrobeniusTwistHom r b) :=
  (rfl)

variable {Λ : (FunctorToTypes.pi fun _ : Fin n ↦ perfectAlgebraWittLatticeFunctor p n k).obj S}

/-- **The locus `X_w(b)` in terms of the relative position of flags.** A tuple `Λ` lies in `X_w(b)`
exactly when at every perfect field point `Λ` and `bσ(Λ)` are flags in relative position `w`. -/
theorem mem_wittIwahoriLocus_iff_forall_hasChainPosition : Λ ∈ (wittIwahoriLocus r b w).obj S ↔
    ∀ ⦃K : Type w⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : S.obj →+* K),
      HasChainPosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) w
        (fun i ↦ (Λ i).awayNatCastBaseChange (WittVector.map φ))
        fun j ↦ (wittFrobeniusTwist r (wittMapGL S.obj b) (Λ j)).awayNatCastBaseChange
          (WittVector.map φ) := by
  rw [wittIwahoriLocus, mem_wittChainPositionLocus]
  simp only [NatTrans.id_app, ConcreteCategory.id_apply, FunctorToTypes.piMap_app_apply,
    wittFrobeniusTwistHom_app_apply]

/-- A tuple `Λ` lies in `X_w(b)` exactly when it is a point of the affine flag variety and `Λ i` and
`bσ(Λ j)` are in the relative position of `L i` and `m_w L j` at every perfect field point, for all
`i` and `j`. -/
@[simp↓]
theorem mem_wittIwahoriLocus : Λ ∈ (wittIwahoriLocus r b w).obj S ↔
    Λ ∈ (wittFlags p k n).obj S ∧ ∀ i j, HasWittRelativePosition (chainPosition w i j) (Λ i)
      (wittFrobeniusTwist r (wittMapGL S.obj b) (Λ j)) := by
  rw [mem_wittIwahoriLocus_iff_forall_hasChainPosition, mem_wittFlags]
  refine ⟨fun h ↦ ⟨fun K _ _ _ φ ↦ (h φ).isStandardChain_left,
    fun i j ↦ hasWittRelativePosition_iff.mpr fun K _ _ _ φ ↦ (h φ).hasRelativePosition i j⟩,
    fun h K _ _ _ φ ↦ ?_⟩
  refine ((h.1 φ).hasChainPosition_iff_forall_hasRelativePosition ?_
    (WittVector.irreducible p)).mpr fun i j ↦ hasWittRelativePosition_iff.mp (h.2 i j) φ
  simpa only [awayNatCastBaseChange_wittFrobeniusTwist] using (h.1 φ).wittFrobeniusTwist r _

variable (r b w) in
/-- The locus `X_w(b)` is contained in the affine flag variety. -/
theorem wittIwahoriLocus_le_wittFlags : wittIwahoriLocus.{w} r b w ≤ wittFlags p k n :=
  fun _ _ hΛ ↦ (mem_wittIwahoriLocus.1 hΛ).1

/-- Over a nonzero ring, a flag lies in at most one of the loci `X_w(b)`. -/
theorem eq_of_mem_wittIwahoriLocus [Nontrivial S.obj] (h : Λ ∈ (wittIwahoriLocus r b w).obj S)
    (h' : Λ ∈ (wittIwahoriLocus r b w').obj S) : w = w' :=
  eq_of_mem_wittChainPositionLocus h h'

/-- **The locus `X_w(b)` is locally closed in the affine flag variety.** For each tuple `Λ`
of lattices over `S` there are ideals `I` and `J` of `S` such that the base change of `Λ` along
`f : S → T` lies in `X_w(b)` if and only if it is a point of the affine flag variety, `f` kills `I`
and `J` generates the unit ideal of `T`. The first condition holds when `Λ` itself is a point of the
affine flag variety. -/
theorem exists_ideals_map_mem_wittIwahoriLocus_iff (r : ℕ)
    (b : GL (Fin n) (Localization.Away (p : 𝕎 k)))
    (w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n))
    (Λ : (FunctorToTypes.pi fun _ : Fin n ↦ perfectAlgebraWittLatticeFunctor p n k).obj S) :
    ∃ I J : Ideal S.obj, ∀ {T : (CommAlgCat.isPerfectFpAlgebra.{w} (R := k) p).FullSubcategory}
      (f : S ⟶ T), (FunctorToTypes.pi fun _ : Fin n ↦
          perfectAlgebraWittLatticeFunctor p n k).map f Λ ∈ (wittIwahoriLocus r b w).obj T ↔
        (FunctorToTypes.pi fun _ : Fin n ↦ perfectAlgebraWittLatticeFunctor p n k).map f Λ ∈
            (wittFlags p k n).obj T ∧ I ≤ RingHom.ker (f.hom.hom : S.obj →+* T.obj) ∧
          J.map (f.hom.hom : S.obj →+* T.obj) = ⊤ := by
  obtain ⟨I, hI⟩ := exists_ideal_map_mem_wittRelativePositionLELocus_iff
    (fun e : Fin n × Fin n ↦ chainPosition w e.1 e.2) (fun e ↦ FunctorToTypes.pi.π _ e.1)
    (fun e ↦ FunctorToTypes.pi.π _ e.2 ≫ wittFrobeniusTwistHom r b) Λ
  obtain ⟨J, hJ⟩ := exists_ideal_map_mem_wittRelativePositionLocus_iff
    (fun e : Fin n × Fin n ↦ chainPosition w e.1 e.2) (fun e ↦ FunctorToTypes.pi.π _ e.1)
    (fun e ↦ FunctorToTypes.pi.π _ e.2 ≫ wittFrobeniusTwistHom r b) Λ
  refine ⟨I, J, fun {T} f ↦ ?_⟩
  rw [← hI, ← hJ, mem_wittRelativePositionLocus, mem_wittIwahoriLocus]
  simp only [Prod.forall, NatTrans.comp_app_apply, wittFrobeniusTwistHom_app_apply,
    FunctorToTypes.pi.π_app_apply]

variable (r b w) in
/-- A tuple of lattices over a perfect field lies in `X_w(b)` if this holds over some perfect
extension field. -/
theorem isFieldwiseEmbedding_wittIwahoriLocus_ι :
    IsFieldwiseEmbedding (wittIwahoriLocus.{w} r b w).ι :=
  isFieldwiseEmbedding_wittChainPositionLocus_ι _ _ _

variable (r b w) in
/-- **The locus `X_w(b)` preserves intersections of perfect fields.** -/
theorem preservesFieldIntersections_wittIwahoriLocus :
    PreservesFieldIntersections (wittIwahoriLocus.{w} r b w).toFunctor :=
  (PreservesFieldIntersections.pi fun _ ↦
    preservesFieldIntersections_perfectAlgebraWittLatticeFunctor p k n).of_isFieldwiseEmbedding
      (isFieldwiseEmbedding_wittIwahoriLocus_ι r b w)

variable (r b w) in
/-- **Forgetting the flag.** The map `Λ ↦ Λ i` sends `X_w(b)` to the spherical locus of the relative
position of `L i` and `m_w L i`. For the last index `i`, for which `L i` is the standard lattice,
this is the cocharacter `-a` of `w = (a, τ)`
(`TauCeti.ProjectiveLattice.chainPosition_of_isMax`). -/
theorem wittIwahoriLocus_le_preimage_wittSphericalLocus (i : Fin n) :
    wittIwahoriLocus.{w} r b w ≤
      (wittSphericalLocus r b (chainPosition w i i)).preimage (FunctorToTypes.pi.π _ i) :=
  fun _ _ hΛ ↦ mem_wittSphericalLocus.mpr ((mem_wittIwahoriLocus.mp hΛ).2 i i)

/-- Changing `b` to its `σ`-conjugate `h b σ(h)⁻¹` translates `X_w(b)` by `h`. -/
theorem preimage_wittIwahoriLocus_twistedConj (h : GL (Fin n) (Localization.Away (p : 𝕎 k))) :
    (wittIwahoriLocus.{w} r (h * b * (wittFrobeniusGL p (Fin n) r k h)⁻¹) w).preimage
        (FunctorToTypes.piMap fun _ ↦ wittTranslateHom h) = wittIwahoriLocus r b w := by
  ext S Λ
  have hflag := Set.ext_iff.mp
    (congrFun (congrArg Subfunctor.obj (preimage_wittFlags_piMap_wittTranslateHom h)) S) Λ
  rw [Subfunctor.preimage_obj, Set.mem_preimage] at hflag ⊢
  rw [mem_wittIwahoriLocus, mem_wittIwahoriLocus, hflag, map_mul, map_mul, map_inv,
    wittMapGL_wittFrobeniusGL]
  simp only [FunctorToTypes.piMap_app_apply, wittTranslateHom_app_apply]
  refine and_congr_right fun _ ↦ forall₂_congr fun i j ↦ ?_
  exact (iff_of_eq <| congrArg (HasWittRelativePosition _ _)
    (wittFrobeniusTwist_mul_mul_inv_smul r _ _ _ _)).trans (hasWittRelativePosition_smul_iff _)

/-- Over a perfect field, `Λ` lies in `X_w(b)` exactly when `Λ` and `bσ(Λ)` are in relative position
`w`. -/
theorem mem_wittIwahoriLocus_iff_of_isField (hS : IsField S.obj) :
    Λ ∈ (wittIwahoriLocus r b w).obj S ↔
      HasChainPosition (B := 𝕎 S.obj) (K := Localization.Away (p : 𝕎 S.obj))
        (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 S.obj)) w Λ
          fun j ↦ wittFrobeniusTwist r (wittMapGL S.obj b) (Λ j) := by
  rw [wittIwahoriLocus, mem_wittChainPositionLocus_iff_of_isField hS, NatTrans.id_app,
    ConcreteCategory.id_apply, piMap_wittFrobeniusTwistHom_app_apply]

/-- **Base change of the points `g L` of `X_w(b)`.** Let `L` be the standard chain of lattices, and
let `φ : S ⟶ T` be a map of perfect `k`-algebras which is the structure map of an `S`-algebra `T`.
Then `φ` sends the point `g L` over `S` to the point `g L` over `T`. -/
theorem wittIwahoriLocus_toFunctor_map_smul_standardChain
    {T : (CommAlgCat.isPerfectFpAlgebra.{w} (R := k) p).FullSubcategory} [Algebra S.obj T.obj]
    {φ : S ⟶ T} (hφ : (φ.hom.hom : S.obj →+* T.obj) = algebraMap S.obj T.obj)
    {g : GL (Fin n) (Localization.Away (p : 𝕎 S.obj))}
    (hg : (fun i ↦ g • standardChain (IsLocalization.Away.algebraMap_isUnit
        (S := Localization.Away (p : 𝕎 S.obj)) (p : 𝕎 S.obj)) i) ∈
      (wittIwahoriLocus r b w).obj S) :
    ((wittIwahoriLocus.{w} r b w).toFunctor.map φ ⟨_, hg⟩).val =
      fun i ↦ wittMapGL T.obj g • standardChain (IsLocalization.Away.algebraMap_isUnit
        (S := Localization.Away (p : 𝕎 T.obj)) (p : 𝕎 T.obj)) i := by
  rw [Subfunctor.toFunctor_map_val, pi_map_smul_standardChain, hφ, ← wittMapGL_def]

section Field

variable {K : Type w} [Field K] [Algebra k K]
  {hK : CommAlgCat.isPerfectFpAlgebra p (CommAlgCat.of k K)}

/-- **The loci `X_w(b)` cover the affine flag variety** on perfect field points. -/
theorem iUnion_wittIwahoriLocus_obj_field :
    ⋃ w, (wittIwahoriLocus r b w).obj ⟨CommAlgCat.of k K, hK⟩ =
      (wittFlags p k n).obj ⟨CommAlgCat.of k K, hK⟩ := by
  refine subset_antisymm (Set.iUnion_subset fun w ↦ wittIwahoriLocus_le_wittFlags r b w _)
    fun Λ hΛ ↦ ?_
  have := hK.perfectRing
  have : CharP K p := hK.charP_of_nontrivial
  have hΛ := mem_wittFlags_field_iff.mp hΛ
  obtain ⟨w, hw⟩ := hΛ.exists_hasChainPosition (hΛ.wittFrobeniusTwist r (wittMapGL K b))
    (WittVector.irreducible p)
  exact Set.mem_iUnion.mpr ⟨w, (mem_wittIwahoriLocus_iff_of_isField (Field.toIsField K)).mpr hw⟩

/-- **Comparison with the affine Deligne–Lusztig points.** On a perfect field point, the flag `g L`
lies in `X_w(b)` if and only if the coset `g I` of the Iwahori subgroup `I` of `GL_n(W(K))` is an
affine Deligne–Lusztig point for `b` and `m_w`, that is `g⁻¹ b σ(g) ∈ I m_w I`. -/
theorem smul_standardChain_mem_wittIwahoriLocus_iff [CharP K p] [PerfectRing K p]
    (g : GL (Fin n) (Localization.Away (p : 𝕎 K))) :
    (fun i ↦ (g • standardChain (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) i :
        ProjectiveLattice (𝕎 K) (Localization.Away (p : 𝕎 K))
          (Fin n → Localization.Away (p : 𝕎 K)))) ∈
        (wittIwahoriLocus r b w).obj ⟨CommAlgCat.of k K, hK⟩ ↔
      (g : GL (Fin n) (Localization.Away (p : 𝕎 K)) ⧸ (iwahori (Fin n) (𝕎 K)).map
          (GeneralLinearGroup.map (algebraMap (𝕎 K) (Localization.Away (p : 𝕎 K))))) ∈
        affineDeligneLusztigPoints (wittFrobeniusGL p (Fin n) r K)
          ((iwahori (Fin n) (𝕎 K)).map
            (GeneralLinearGroup.map (algebraMap (𝕎 K) (Localization.Away (p : 𝕎 K)))))
          (wittMapGL K b) (iwahoriWeylLift (IsLocalization.Away.algebraMap_isUnit
            (S := Localization.Away (p : 𝕎 K)) (p : 𝕎 K)).unit w) := by
  refine (mem_wittIwahoriLocus_iff_of_isField (Field.toIsField K)).trans ?_
  rw [mk_mem_affineDeligneLusztigPoints_iff _ (mapsTo_wittFrobeniusGL_iwahori r),
    MonoidHom.twistedConjugate_apply, mul_assoc, iwahori,
    (WittVector.irreducible p).maximalIdeal_eq, ← hasChainPosition_smul_standardChain_iff]
  simp only [wittFrobeniusTwist_smul, awayNatCastBaseChange_standardChain _ _
    (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K))]

/-- Let `L` be the standard chain of lattices over a perfect field, `I` the Iwahori subgroup, and
`m_w` the monomial lift of an element `w` of the Iwahori–Weyl group. If `g⁻¹ b σ(g) = l m_w` for
an element `l` of `I`, then the flag `g L` lies in `X_w(b)`. -/
theorem smul_standardChain_mem_wittIwahoriLocus_of_twistedConjugate_eq_mul
    [CharP K p] [PerfectRing K p] {g l : GL (Fin n) (Localization.Away (p : 𝕎 K))}
    (hl : l ∈ (iwahori (Fin n) (𝕎 K)).map
      (GeneralLinearGroup.map (algebraMap (𝕎 K) (Localization.Away (p : 𝕎 K)))))
    (hg : (wittFrobeniusGL p _ r K).twistedConjugate (wittMapGL K b) g =
      l * iwahoriWeylLift (IsLocalization.Away.algebraMap_isUnit
        (S := Localization.Away (p : 𝕎 K)) (p : 𝕎 K)).unit w) :
    (fun i ↦ g • standardChain (IsLocalization.Away.algebraMap_isUnit
        (S := Localization.Away (p : 𝕎 K)) (p : 𝕎 K)) i) ∈
      (wittIwahoriLocus r b w).obj ⟨.of k K, hK⟩ := by
  rw [smul_standardChain_mem_wittIwahoriLocus_iff, mk_mem_affineDeligneLusztigPoints_iff _
    (mapsTo_wittFrobeniusGL_iwahori r), hg]
  exact DoubleCoset.mem_doubleCoset.2 ⟨l, hl, 1, one_mem _, (mul_one _).symm⟩

/-- Let `L` be the standard chain of lattices over a perfect field and `m_w` the monomial lift of an
element `w` of the Iwahori–Weyl group. If `g⁻¹ b σ(g) = m_w`, then the flag `g L` lies in
`X_w(b)`. -/
theorem smul_standardChain_mem_wittIwahoriLocus_of_twistedConjugate_eq
    {g : GL (Fin n) (Localization.Away (p : 𝕎 K))}
    (hg : (wittFrobeniusGL p _ r K).twistedConjugate (wittMapGL K b) g =
      iwahoriWeylLift (IsLocalization.Away.algebraMap_isUnit
        (S := Localization.Away (p : 𝕎 K)) (p : 𝕎 K)).unit w) :
    (fun i ↦ g • standardChain (IsLocalization.Away.algebraMap_isUnit
        (S := Localization.Away (p : 𝕎 K)) (p : 𝕎 K)) i) ∈
      (wittIwahoriLocus r b w).obj ⟨.of k K, hK⟩ := by
  have := hK.perfectRing
  have : CharP K p := hK.charP_of_nontrivial
  exact smul_standardChain_mem_wittIwahoriLocus_of_twistedConjugate_eq_mul (one_mem _)
    (hg.trans (one_mul _).symm)

end Field

end TauCeti.ADLV
