/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.FieldIntersection
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Spherical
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
  when `Λ` and `bσ(Λ)` are in relative position `w` at every perfect field point.
* `TauCeti.ADLV.smul_standardChain_mem_wittIwahoriLocus_iff`: on perfect field points, `g L` lies in
  `X_w(b)` if and only if the coset of `g` is an affine Deligne–Lusztig point
  `g⁻¹ b σ(g) ∈ I m_w I`, comparing with `TauCeti.ADLV.affineDeligneLusztigPoints`.
  In particular it does if `g⁻¹ b σ(g) = m_w`
  (`TauCeti.ADLV.smul_standardChain_mem_wittIwahoriLocus_of_twistedConjugate_eq`).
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

universe w u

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

end Twist

variable {k : Type u} [CommRing k] {n r : ℕ}
  {b : GL (Fin n) (Localization.Away (p : WittVector p k))}
  {w w' : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)}
  {S : (CommAlgCat.isPerfectFpAlgebra.{w} (R := k) p).FullSubcategory}

/-- Base change along `k → S` carries the monomial lift of `w` for the unit `p` to the one over
`S`. This is not a `simp` lemma: its left side is not in `simp` normal form, because `simp` rewrites
the image of `p : W(k)` in `W(k)[1/p]`, which occurs in the unit, to the numeral `p`. -/
theorem wittMapGL_iwahoriWeylLift (k S : Type*) [CommRing k] [CommRing S] [Algebra k S] {n : ℕ}
    (w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)) :
    wittMapGL S (iwahoriWeylLift (IsLocalization.Away.algebraMap_isUnit
        (S := Localization.Away (p : 𝕎 k)) (p : 𝕎 k)).unit w) =
      iwahoriWeylLift (IsLocalization.Away.algebraMap_isUnit
        (S := Localization.Away (p : 𝕎 S)) (p : 𝕎 S)).unit w := by
  rw [wittMapGL_def, map_iwahoriWeylLift, Localization.unitsMap_awayNatCastMap_unit]

variable (r b w) in
/-- **The affine Deligne–Lusztig locus `X_w(b)` at Iwahori level**: the points `Λ` of the affine
flag variety such that `Λ i` and `bσ(Λ j)` are in the relative position of `L i` and `m_w L j` at
every perfect field point, for all `i` and `j`. Equivalently, the flags `Λ` and `bσ(Λ)` are in
relative position `w` at every such point
(`TauCeti.ADLV.mem_wittIwahoriLocus_iff_forall_hasChainPosition`). -/
noncomputable def wittIwahoriLocus :
    Subfunctor (FunctorToTypes.pi fun _ : Fin n ↦ perfectAlgebraWittLatticeFunctor.{u, w} p n k) :=
  wittFlags p k n ⊓ wittRelativePositionLocus
    (fun e : Fin n × Fin n ↦ chainPosition w e.1 e.2) (fun e ↦ FunctorToTypes.pi.π _ e.1)
      fun e ↦ FunctorToTypes.pi.π _ e.2 ≫ wittFrobeniusTwistHom r b

variable {Λ : (FunctorToTypes.pi fun _ : Fin n ↦ perfectAlgebraWittLatticeFunctor p n k).obj S}

/-- Unfolds `TauCeti.ADLV.wittIwahoriLocus`. -/
@[simp↓]
theorem mem_wittIwahoriLocus : Λ ∈ (wittIwahoriLocus r b w).obj S ↔
    Λ ∈ (wittFlags p k n).obj S ∧ ∀ i j, HasWittRelativePosition (chainPosition w i j) (Λ i)
      (wittFrobeniusTwist r (wittMapGL S.obj b) (Λ j)) := by
  rw [wittIwahoriLocus, Subfunctor.min_obj, Set.mem_inter_iff, mem_wittRelativePositionLocus]
  simp only [Prod.forall, NatTrans.comp_app, ConcreteCategory.comp_apply,
    wittFrobeniusTwistHom_app_apply, FunctorToTypes.pi.π_app_apply]

variable (r b w) in
/-- The locus `X_w(b)` is contained in the affine flag variety. -/
theorem wittIwahoriLocus_le_wittFlags : wittIwahoriLocus.{w} r b w ≤ wittFlags p k n :=
  inf_le_left

/-- **The locus `X_w(b)` in terms of the relative position of flags.** A tuple `Λ` lies in `X_w(b)`
exactly when at every perfect field point `Λ` and `bσ(Λ)` are flags in relative position `w`. -/
theorem mem_wittIwahoriLocus_iff_forall_hasChainPosition : Λ ∈ (wittIwahoriLocus r b w).obj S ↔
    ∀ ⦃K : Type w⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : S.obj →+* K),
      HasChainPosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) w
        (fun i ↦ (Λ i).awayNatCastBaseChange (WittVector.map φ))
        fun j ↦ (wittFrobeniusTwist r (wittMapGL S.obj b) (Λ j)).awayNatCastBaseChange
          (WittVector.map φ) := by
  rw [mem_wittIwahoriLocus, mem_wittFlags]
  refine ⟨fun h K _ _ _ φ ↦ ?_, fun h ↦ ⟨fun K _ _ _ φ ↦ (h φ).isStandardChain_left,
    fun i j ↦ hasWittRelativePosition_iff.mpr fun K _ _ _ φ ↦ (h φ).hasRelativePosition i j⟩⟩
  refine ((h.1 φ).hasChainPosition_iff_forall_hasRelativePosition ?_
    (WittVector.irreducible p)).mpr fun i j ↦ hasWittRelativePosition_iff.mp (h.2 i j) φ
  simpa only [awayNatCastBaseChange_wittFrobeniusTwist] using (h.1 φ).wittFrobeniusTwist r _

/-- Over a nonzero ring, a flag lies in at most one of the loci `X_w(b)`. -/
theorem eq_of_mem_wittIwahoriLocus [Nontrivial S.obj] (h : Λ ∈ (wittIwahoriLocus r b w).obj S)
    (h' : Λ ∈ (wittIwahoriLocus r b w').obj S) : w = w' :=
  eq_of_forall_chainPosition_eq_comp fun i j ↦
    HasWittRelativePosition.exists_perm (A := S.obj) ((mem_wittIwahoriLocus.mp h).2 i j)
      ((mem_wittIwahoriLocus.mp h').2 i j) S.property.natCast_eq_zero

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
  rw [wittIwahoriLocus, Subfunctor.min_obj, Set.mem_inter_iff, hJ, hI]

variable (r b w) in
/-- A tuple of lattices over a perfect field lies in `X_w(b)` if this holds over some perfect
extension field. -/
theorem isFieldwiseEmbedding_wittIwahoriLocus_ι :
    IsFieldwiseEmbedding (wittIwahoriLocus.{w} r b w).ι :=
  (isFieldwiseEmbedding_wittFlags_ι p k n).inf
    (isFieldwiseEmbedding_wittRelativePositionLocus_ι _ _ _)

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

section Field

variable {K : Type w} [Field K] [Algebra k K]
  {hK : CommAlgCat.isPerfectFpAlgebra p (CommAlgCat.of k K)}

/-- On a perfect field point, membership in `X_w(b)` says that the flags `Λ` and `bσ(Λ)` over the
discrete valuation ring `W(K)` are in relative position `w`. -/
theorem mem_wittIwahoriLocus_field_iff
    {Λ : Fin n → ProjectiveLattice (𝕎 K) (Localization.Away (p : 𝕎 K))
      (Fin n → Localization.Away (p : 𝕎 K))} :
    Λ ∈ (wittIwahoriLocus r b w).obj ⟨CommAlgCat.of k K, hK⟩ ↔
      HasChainPosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) w Λ
        fun j ↦ wittFrobeniusTwist r (wittMapGL K b) (Λ j) := by
  refine mem_wittIwahoriLocus_iff_forall_hasChainPosition.trans
    ⟨fun h ↦ ?_, fun h _ _ _ _ _ ↦ h.awayNatCastBaseChange _ _⟩
  have := hK.perfectRing
  have : CharP K p := hK.charP_of_nontrivial
  simpa only [WittVector.map_id, awayNatCastBaseChange_id] using h (RingHom.id K)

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
  exact Set.mem_iUnion.mpr ⟨w, mem_wittIwahoriLocus_field_iff.mpr hw⟩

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
  rw [mk_mem_affineDeligneLusztigPoints_iff _ (mapsTo_wittFrobeniusGL_iwahori r),
    MonoidHom.twistedConjugate_apply, mem_wittIwahoriLocus_field_iff, mul_assoc,
    ← hasChainPosition_smul_standardChain_iff (WittVector.irreducible p).maximalIdeal_eq]
  simp only [wittFrobeniusTwist_smul, awayNatCastBaseChange_standardChain _ _
    (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K))]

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
  rw [smul_standardChain_mem_wittIwahoriLocus_iff, mk_mem_affineDeligneLusztigPoints_iff _
    (mapsTo_wittFrobeniusGL_iwahori r), hg]
  exact DoubleCoset.mem_doubleCoset_self _ _ _

end Field

end TauCeti.ADLV
