/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Dimension.Basic
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Iwahori
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.CoxeterReduction
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Dimension.Fiber
import TauCeti.GroupTheory.Perm.LongestElement
import TauCeti.NumberTheory.HeckeStacks.ADLV.Dimension.MinimalDisplacement
import TauCeti.NumberTheory.HeckeStacks.ADLV.FieldExtension

/-!
# Affine Deligne–Lusztig loci of Iwahori level over the spherical ones

Let `k` be a field and `X_w(b)` the affine Deligne–Lusztig loci of `GL_(n+1)` in the Witt vector
affine flag variety, and `X_μ(b)` those in the affine Grassmannian. A flag `p Λ_n ⊆ Λ_0 ⊆ ⋯ ⊆ Λ_n`
has the lattice `Λ_n` as its last member, and the flags with a given last member are the points of
the finite flag variety of `GL_(n+1)`. This file proves that the forgetful map `Λ ↦ Λ_n` raises
dimensions by exactly `ℓ(w₀) = n (n + 1) / 2`, the dimension of the finite flag variety: for every
locus `B` of lattices in which membership can be tested after an extension of perfect fields,

`dim {Λ | Λ_n ∈ B} = dim B + n (n + 1) / 2`.

If `b` has a flag in the relative position `w = x t_λ y` to its Frobenius twist, for permutations
`x` and `y`, then its last member has the relative position `-λ`, up to the order of the entries. So
the flags over `X_μ(b)` are the disjoint union of the loci `X_w(b)` for the finitely many elements
`w` of the double coset of `t_{-μ}` under the finite Weyl group. This gives

`max_{w ∈ W₀ t_{-μ} W₀} dim X_w(b) = dim X_μ(b) + n (n + 1) / 2`,

and in particular an upper bound for the dimension of every locus `X_w(b)` in terms of a spherical
one. There is no hypothesis on `b`, on the field `k` or on the power of the Frobenius.

## The proof

The fibre over a lattice `g L_n` over an algebraically closed field is the locus of the flags with
last member the standard lattice `L_n`, translated by `g`. To find its dimension, compare it with
the locus of all flags whose last member is fixed by the Frobenius. By Lang's theorem such a lattice
is defined over the algebraically closed base field, so the larger locus has the same dimension. It
is the union of the loci `X_x(1)` for the permutations `x`, and these have the dimension `ℓ(x)`.

## Main results

* `TauCeti.ADLV.dimension_wittFlags_inf_preimage`: the dimension of the locus of the flags with last
  member in `B`.
* `TauCeti.ADLV.iSup_dimension_wittIwahoriLocus`: the largest dimension of `X_w(b)` for `w` in the
  double coset of `t_{-μ}`.
* `TauCeti.ADLV.exists_dimension_wittIwahoriLocus_eq_add`: it is attained.
* `TauCeti.ADLV.dimension_wittIwahoriLocus_le_add`: the bound for the dimension of `X_w(b)`.

## References

* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), 367–404, Theorem 10.1, which compares `X_μ(b)` with the locus of the longest element
  of the double coset.
* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, §2.
* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), 403–492.
-/

public section

open CategoryTheory Equiv Matrix MonoidHom SemidirectProduct TauCeti.CommAlgCat
  TauCeti.FunctorOfPoints.Perfect

namespace TauCeti.ADLV

open AffineGrassmannian GeneralLinear ProjectiveLattice

universe w u

variable {p : ℕ} [Fact p.Prime]

/-- The ring `W(A)`. -/
local notation "𝕎" => WittVector p
/-- `W(A)[1/p]`. -/
local notation "𝕃" A:max => Localization.Away (p : WittVector p A)

variable {n : ℕ} {k : Type u}

/-- The lattices in `W(A)[1/p]^(n+1)`. -/
local notation "𝔏" A:max => ProjectiveLattice (WittVector p A)
  (Localization.Away (p : WittVector p A)) (Fin (n + 1) → Localization.Away (p : WittVector p A))

variable (p n k) in
/-- The functor of tuples of `n + 1` lattices, which contains the affine flag variety. -/
private noncomputable abbrev tuples [CommRing k] : PerfectFpAlgCat.{w} p k ⥤ Type w :=
  FunctorToTypes.pi fun _ : Fin (n + 1) ↦ perfectAlgebraWittLatticeFunctor.{u, w} p (n + 1) k

variable (p n k) in
/-- The flags whose last member is the standard lattice. -/
private noncomputable def standardFlags [CommRing k] : Subfunctor (tuples.{w} p n k) where
  obj S := {Λ | Λ ∈ (wittFlags p k (n + 1)).obj S ∧ Λ (Fin.last n) =
    standard (𝕎 S.obj) (𝕃 S.obj) (Fin (n + 1))}
  map {S T} f Λ hΛ := by
    refine ⟨(wittFlags p k (n + 1)).map f hΛ.1, ?_⟩
    rw [FunctorToTypes.pi_map_apply, hΛ.2, perfectAlgebraWittLatticeFunctor_map_apply,
      awayNatCastBaseChange_standard]

/-- The preimage of `B` under `Λ ↦ Λ n` consists of the tuples with last member in `B`. -/
private theorem mem_preimage_last [CommRing k]
    {B : Subfunctor (perfectAlgebraWittLatticeFunctor.{u, w} p (n + 1) k)}
    {S : PerfectFpAlgCat.{w} p k} {Λ : (tuples.{w} p n k).obj S} :
    Λ ∈ (B.preimage (FunctorToTypes.pi.π _ (Fin.last n))).obj S ↔ Λ (Fin.last n) ∈ B.obj S := by
  rw [Subfunctor.preimage_obj, Set.mem_preimage, FunctorToTypes.pi.π_app_apply]

/-- The locus of the flags with last member in `X_μ(b)` is the union of the loci `X_w(b)` for the
finitely many products `w = x t_{-μ} y` with permutations `x` and `y`, so its dimension is the
largest of theirs. -/
private theorem dimension_wittFlags_inf_preimage_wittSphericalLocus [Field k] {r : ℕ}
    (b : GL (Fin (n + 1)) (𝕃 k)) (μ : Fin (n + 1) → ℤ) :
    dimension (wittFlags.{w} p k (n + 1) ⊓
      (wittSphericalLocus r b μ).preimage (FunctorToTypes.pi.π _ (Fin.last n))).toFunctor =
    ⨆ q : Perm (Fin (n + 1)) × Perm (Fin (n + 1)), dimension (wittIwahoriLocus.{w} r b
      (inr q.1 * inl (fun i ↦ .ofAdd (-μ i)) * inr q.2)).toFunctor := by
  have hpos (q : Perm (Fin (n + 1)) × Perm (Fin (n + 1))) : chainPosition
      (inr q.1 * inl (fun i ↦ .ofAdd (-μ i)) * inr q.2 : PermutationWreathProduct
        (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))) (Fin.last n) (Fin.last n) =
      μ ∘ ⇑q.1⁻¹ := by
    rw [chainPosition_of_isMax _ (fun j _ ↦ Fin.le_last j)]
    ext i
    simp
  refine dimension_toFunctor_eq_iSup (fun q ↦ isFieldwiseEmbedding_wittIwahoriLocus_ι r b _)
    (fun q ↦ le_inf (wittIwahoriLocus_le_wittFlags r b _) ?_) fun K hK Λ hΛ ↦ ?_
  · have := wittIwahoriLocus_le_preimage_wittSphericalLocus.{w} r b
      (inr q.1 * inl (fun i ↦ .ofAdd (-μ i)) * inr q.2) (Fin.last n)
    rwa [hpos, wittSphericalLocus_comp_perm] at this
  · obtain ⟨K, _, _, _, _, _, rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hK
    obtain ⟨hΛ, hμ⟩ := hΛ
    rw [← iUnion_wittIwahoriLocus_obj_field (r := r) (b := b)] at hΛ
    obtain ⟨w, hw⟩ := Set.mem_iUnion.1 hΛ
    have hw' := wittIwahoriLocus_le_preimage_wittSphericalLocus r b w (Fin.last n) _ hw
    have : Nontrivial (⟨.of k K, ‹_›⟩ : PerfectFpAlgCat p k).obj := hK.nontrivial
    obtain ⟨σ, hσ⟩ := exists_perm_of_mem_wittSphericalLocus hw' hμ
    rw [chainPosition_of_isMax _ (fun j _ ↦ Fin.le_last j)] at hσ
    refine Set.mem_iUnion.2 ⟨(σ⁻¹, σ * w.right), ?_⟩
    convert hw using 3
    refine SemidirectProduct.ext (funext fun i ↦ ?_) (by simp)
    have := congrFun hσ i
    apply Multiplicative.toAdd.injective
    simp at this ⊢
    omega

/-- The translation `Φ ↦ g Φ` from the flags with last member the standard lattice to all tuples. -/
private noncomputable def translateStandardFlags [CommRing k] (g : GL (Fin (n + 1)) (𝕃 k)) :
    (standardFlags.{w} p n k).toFunctor ⟶ tuples.{w} p n k :=
  (standardFlags.{w} p n k).ι ≫ FunctorToTypes.piMap fun _ ↦ wittTranslateHom g

private theorem translateStandardFlags_app_apply [CommRing k] (g : GL (Fin (n + 1)) (𝕃 k))
    {S : PerfectFpAlgCat.{w} p k}
    {Φ : Fin (n + 1) → ProjectiveLattice (𝕎 S.obj) (𝕃 S.obj) (Fin (n + 1) → 𝕃 S.obj)}
    (hΦ : Φ ∈ (standardFlags.{w} p n k).obj S) :
    (translateStandardFlags g).app S ⟨Φ, hΦ⟩ = fun i ↦ wittMapGL S.obj g • Φ i := by
  rw [translateStandardFlags, NatTrans.comp_app_apply, Subfunctor.ι_app, TypeCat.ofHom_apply]
  exact funext fun i ↦ (FunctorToTypes.piMap_app_apply _ _ i).trans (wittTranslateHom_app_apply g _)

/-- Membership in `standardFlags` can be tested after an extension of perfect fields. -/
private theorem isFieldwiseEmbedding_standardFlags_ι [CommRing k] :
    IsFieldwiseEmbedding (standardFlags.{w} p n k).ι :=
  isFieldwiseEmbedding_ι_iff.2 fun {K L} hK hL φ Λ hΛ ↦ by
    have := hL.nontrivial
    refine ⟨isFieldwiseEmbedding_ι_iff.1 (isFieldwiseEmbedding_wittFlags_ι p k (n + 1)) hK hL φ Λ
      hΛ.1, (preservesFieldIntersections_perfectAlgebraWittLatticeFunctor p k (n + 1)).map_injective
        hK φ ?_⟩
    have h := hΛ.2
    rw [FunctorToTypes.pi_map_apply] at h
    rw [h, perfectAlgebraWittLatticeFunctor_map_apply, awayNatCastBaseChange_standard]

/-- The flags whose last member is fixed by the Frobenius have dimension `ℓ(w₀)`. -/
private theorem dimension_wittFlags_inf_preimage_one_zero [Field k] [CharP k p] :
    dimension (wittFlags.{u} p k (n + 1) ⊓
      (wittSphericalLocus 1 1 0).preimage (FunctorToTypes.pi.π _ (Fin.last n))).toFunctor =
    ((n + 1).choose 2 : ℕ) := by
  classical
  have h (q : Perm (Fin (n + 1)) × Perm (Fin (n + 1))) :
      dimension (wittIwahoriLocus.{u} 1 (1 : GL _ (𝕃 k))
        (inr q.1 * inl (fun i ↦ .ofAdd (-(0 : Fin (n + 1) → ℤ) i)) * inr q.2)).toFunctor =
      ((permCoxeterSystem (n + 1)).length (q.1 * q.2) : ℕ) := by
    have : (inl (fun i ↦ .ofAdd (-(0 : Fin (n + 1) → ℤ) i)) : PermutationWreathProduct
        (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))) = 1 := by
      rw [← map_one SemidirectProduct.inl]
      exact congrArg _ (funext fun i ↦ by simp)
    rw [this, mul_one, ← map_mul, dimension_wittIwahoriLocus_one_inr.{0} one_ne_zero,
      iwahoriWeylLength_diagonalExtendedAffineWeylGroupMulEquiv_inr]
  rw [dimension_wittFlags_inf_preimage_wittSphericalLocus]
  simp only [h]
  refine le_antisymm (iSup_le fun q ↦ ?_) (le_iSup_of_le (1, Fin.revPerm) ?_)
  · rw [← permCoxeterSystem_length_revPerm]
    exact_mod_cast (isLongest_permCoxeterSystem_revPerm _).length_le _
  · rw [one_mul, permCoxeterSystem_length_revPerm]

/-- **The dimension of the finite flag variety.** Over an algebraically closed field of
characteristic `p`, the flags with last member the standard lattice have the dimension
`n (n + 1) / 2`. -/
private theorem dimension_standardFlags [Field k] [IsAlgClosed k] [CharP k p] :
    dimension (standardFlags.{u} p n k).toFunctor = ((n + 1).choose 2 : ℕ) := by
  have hle : standardFlags.{u} p n k ≤ wittFlags.{u} p k (n + 1) ⊓
      (wittSphericalLocus 1 1 0).preimage (FunctorToTypes.pi.π _ (Fin.last n)) := fun S Λ hΛ ↦ by
    refine ⟨hΛ.1, ?_⟩
    rw [mem_preimage_last, mem_wittSphericalLocus_zero_iff, hΛ.2, map_one,
      wittFrobeniusTwist_def, one_smul, awayNatCastBaseChange_standard]
  rw [← dimension_wittFlags_inf_preimage_one_zero (k := k)]
  refine (isFieldwiseEmbedding_standardFlags_ι.homOfLe hle).dimension_le.antisymm
    (dimension_le_iff.2 fun x ↦ ?_)
  have hi := (isFieldwiseEmbedding_wittFlags_ι.{u} p k (n + 1)).inf
    ((isFieldwiseEmbedding_wittSphericalLocus_ι.{u} (r := 1) (1 : GL (Fin (n + 1)) (𝕃 k))
      0).preimage (FunctorToTypes.pi.π _ (Fin.last n)))
  obtain ⟨K, _, _, _, hK, ⟨(Λ : Fin (n + 1) → ProjectiveLattice (𝕎 K) (𝕃 K) (Fin (n + 1) → 𝕃 K)),
    hΛ, h0⟩, rfl, -⟩ := x.exists_isAlgClosed_mk_eq_toENat_trdeg_eq
  have := hK.perfectRing
  have : CharP K p := hK.charP_of_nontrivial
  have h0 := mem_wittSphericalLocus_zero_iff.1 (mem_preimage_last.1 h0)
  obtain ⟨g, hg⟩ := exists_wittMapGL_smul_standard_eq one_ne_zero K h0
  -- The flag `g⁻¹ Λ` has the last member `L_n`, and `Λ` is its translate by `g`.
  have hΦ : (fun i ↦ (wittMapGL K g)⁻¹ • Λ i) ∈ (standardFlags.{u} p n k).obj ⟨.of k K, hK⟩ :=
    ⟨mem_wittFlags_field_iff.2 <| (isStandardChain_smul_iff _).2 (mem_wittFlags_field_iff.1 hΛ),
      (congrArg (fun M : 𝔏 K ↦ (wittMapGL K g)⁻¹ • M) hg.symm).trans
        (inv_smul_smul (wittMapGL K g) (standard (𝕎 K) (𝕃 K) (Fin (n + 1))))⟩
  have ht := translateStandardFlags_app_apply g hΦ
  simp only [smul_inv_smul] at ht
  rw [← hi.trdeg_map, pointSet.map_mk]
  calc _ = ((pointSet.map (translateStandardFlags g)
          (pointSet.mk (Field.toIsField K) ⟨_, hΦ⟩)).trdeg : WithBot ℕ∞) := by
        rw [pointSet.map_mk, ht, Subfunctor.ι_app]
        simp
    _ ≤ _ := (WithBot.coe_le_coe.2 (pointSet.trdeg_map_le _ _)).trans (trdeg_le_dimension _)

/-- The map `Λ ↦ Λ_n` from the flags with last member in `B` to `B`. -/
private noncomputable def lastMember [CommRing k]
    (B : Subfunctor (perfectAlgebraWittLatticeFunctor.{u, w} p (n + 1) k)) :
    (wittFlags.{w} p k (n + 1) ⊓
      B.preimage (FunctorToTypes.pi.π _ (Fin.last n))).toFunctor ⟶ B.toFunctor :=
  Subfunctor.homOfLe inf_le_right ≫ B.fromPreimage (FunctorToTypes.pi.π
    (fun _ ↦ perfectAlgebraWittLatticeFunctor.{u, w} p (n + 1) k) (Fin.last n))

private theorem lastMember_app_val [CommRing k]
    (B : Subfunctor (perfectAlgebraWittLatticeFunctor.{u, w} p (n + 1) k)) {S}
    (x : (wittFlags.{w} p k (n + 1) ⊓
      B.preimage (FunctorToTypes.pi.π _ (Fin.last n))).toFunctor.obj S) :
    ((lastMember B).app S x).val = x.val (Fin.last n) := by
  rw [lastMember, NatTrans.comp_app_apply, Subfunctor.coe_fromPreimage_app_apply,
    FunctorToTypes.pi.π_app_apply, Subfunctor.homOfLe_app, TypeCat.ofHom_apply]

/-- The fibre of `Λ ↦ Λ_n` over a lattice `g L_n` over a perfect field `K` is the
locus of the flags over `K` with last member the standard lattice, translated by `g`. -/
private theorem exists_bijOn_fiber_lastMember [CommRing k]
    (B : Subfunctor (perfectAlgebraWittLatticeFunctor.{u, w} p (n + 1) k))
    {K : Type w} [Field K] [Algebra k K]
    (hK : CommAlgCat.isPerfectFpAlgebra p (.of k K)) (Λ : B.toFunctor.obj ⟨.of k K, hK⟩) :
    ∃ j : (standardFlags.{w} p n K).toFunctor ⟶
        perfectRestrictScalars (p := p) (algebraMap k K) ⋙ (wittFlags.{w} p k (n + 1) ⊓
          B.preimage (FunctorToTypes.pi.π _ (Fin.last n))).toFunctor,
      ∀ T : PerfectFpAlgCat.{w} p K, Set.BijOn (j.app T) Set.univ
        ((fiber (S := ⟨.of k K, hK⟩) (lastMember B) Λ).obj T) := by
  have := hK.perfectRing
  have : CharP K p := hK.charP_of_nontrivial
  obtain ⟨g, hg⟩ := exists_GL_smul_standard_eq (B := 𝕎 K) (K := 𝕃 K)
    (Submonoid.powers (p : 𝕎 K)) Λ.val
  let C := wittFlags.{w} p k (n + 1) ⊓ B.preimage (FunctorToTypes.pi.π _ (Fin.last n))
  let R := perfectRestrictScalars (p := p) (algebraMap k K)
  -- The restriction of `T` to `k` has the same underlying ring as `T`, so the functor of tuples of
  -- lattices over `K` is by definition the restriction of the one over `k`.
  let t : (standardFlags.{w} p n K).toFunctor ⟶ R ⋙ tuples.{w} p n k := translateStandardFlags g
  have hΛ (T : PerfectFpAlgCat.{w} p K) : (perfectAlgebraWittLatticeFunctor.{u, w} p (n + 1) k).map
      (perfectStructureMap (S := ⟨.of k K, hK⟩) T) Λ.val =
      wittMapGL T.obj g • standard (𝕎 T.obj) (𝕃 T.obj) (Fin (n + 1)) := by
    rw [← hg]
    exact perfectAlgebraWittLatticeFunctor_map_perfectStructureMap_smul_standard
      (S := ⟨.of k K, hK⟩) T g
  have hC (T : PerfectFpAlgCat.{w} p K) (Φ : (standardFlags.{w} p n K).toFunctor.obj T) :
      t.app T Φ ∈ C.obj (R.obj T) := by
    obtain ⟨Φ, hΦ⟩ := Φ
    refine translateStandardFlags_app_apply g hΦ ▸
      ⟨(smul_mem_wittFlags_perfectRestrictScalars_iff g T).2 hΦ.1, mem_preimage_last.2 ?_⟩
    exact ((hΛ T).trans (congrArg (wittMapGL T.obj g • ·) hΦ.2.symm)) ▸ B.map _ Λ.property
  let j : (standardFlags.{w} p n K).toFunctor ⟶ R ⋙ C.toFunctor :=
    Subfunctor.lift (G := C.whiskerLeft R) t (by
      rintro T _ ⟨Φ, rfl⟩
      exact (C.mem_whiskerLeft_obj_iff R _).2 (hC T Φ)) ≫ (C.whiskerLeftToFunctorIso R).inv
  have hj {T} (Φ : (standardFlags.{w} p n K).toFunctor.obj T) : (j.app T Φ).val = t.app T Φ := by
    rw [NatTrans.comp_app_apply, C.whiskerLeftToFunctorIso_inv_app_val]
    -- By the definition of `Subfunctor.lift`, the point `lift t Φ` is `t Φ` with a proof of
    -- membership. The restriction of scalars in the type of `t` prevents a rewrite.
    rfl
  -- The translation by `g` is a bijection from the flags with last member `L_n` to the fibre.
  refine ⟨j, fun T ↦ ⟨fun Φ _ ↦ mem_fiber.2 (Subtype.ext ?_), fun Φ _ Φ' _ h ↦ ?_,
    fun x hx ↦ ?_⟩⟩
  · refine ((lastMember_app_val B _).trans (congrFun (hj Φ) _)).trans (.trans ?_ (hΛ T).symm)
    exact (congrFun (translateStandardFlags_app_apply g Φ.property) _).trans
      (congrArg (wittMapGL T.obj g • ·) Φ.property.2)
  · have h := (hj Φ).symm.trans ((congrArg Subtype.val h).trans (hj Φ'))
    have h := (translateStandardFlags_app_apply g Φ.property).symm.trans
      (h.trans (translateStandardFlags_app_apply g Φ'.property))
    exact Subtype.ext (funext fun i ↦
      MulAction.injective (β := 𝔏 T.obj) (wittMapGL T.obj g) (congrFun h i))
  · obtain ⟨(x : Fin (n + 1) → 𝔏 T.obj), hxC⟩ := x
    have hx : x (Fin.last n) = wittMapGL T.obj g • standard (𝕎 T.obj) (𝕃 T.obj) (Fin (n + 1)) :=
      (lastMember_app_val B _).symm.trans ((congrArg Subtype.val (mem_fiber.1 hx)).trans (hΛ T))
    obtain ⟨Φ, rfl⟩ : ∃ Φ : Fin (n + 1) → 𝔏 T.obj, (fun i ↦ wittMapGL T.obj g • Φ i) = x :=
      ⟨fun i ↦ (wittMapGL T.obj g)⁻¹ • x i, funext fun i ↦ smul_inv_smul _ _⟩
    have hΦ : Φ ∈ (standardFlags.{w} p n K).obj T :=
      ⟨(smul_mem_wittFlags_perfectRestrictScalars_iff g T).1 hxC.1,
        MulAction.injective (β := 𝔏 T.obj) (wittMapGL T.obj g) hx⟩
    exact ⟨⟨Φ, hΦ⟩, trivial, Subtype.ext ((hj _).trans (translateStandardFlags_app_apply g hΦ))⟩

/-- **The dimension of a bundle of flag varieties.** Let `k` be a field and let `B` be a locus of
lattices in which membership can be tested after an extension of perfect fields. Then the locus of
the flags with last member in `B` has the dimension `dim B + n (n + 1) / 2`. Here `n (n + 1) / 2` is
the dimension of the finite flag variety of `GL_(n+1)`. -/
theorem dimension_wittFlags_inf_preimage [Field k]
    {B : Subfunctor (perfectAlgebraWittLatticeFunctor.{u, w} p (n + 1) k)}
    (hB : IsFieldwiseEmbedding B.ι) :
    dimension (wittFlags.{w} p k (n + 1) ⊓
      B.preimage (FunctorToTypes.pi.π _ (Fin.last n))).toFunctor =
    dimension B.toFunctor + ((n + 1).choose 2 : ℕ) := by
  refine dimension_eq_dimension_add_of_bijOn (π := lastMember B)
    ((preservesFieldIntersections_perfectAlgebraWittLatticeFunctor p k
      (n + 1)).of_isFieldwiseEmbedding hB) fun K _ _ _ hK Λ ↦ ?_
  have : CharP K p := hK.charP_of_nontrivial
  obtain ⟨j, hj⟩ := exists_bijOn_fiber_lastMember B hK Λ
  exact ⟨_, j, fun T _ ↦ hj T, dimension_standardFlags⟩

section Spherical

variable [Field k] {r : ℕ}
  (b : GL (Fin (n + 1)) (Localization.Away (p : WittVector p k)))

/-- **The spherical and the Iwahori level.** The largest dimension of an affine Deligne–Lusztig
locus `X_w(b)` in the affine flag variety, for `w` in the double coset of the translation by `-μ`
under the finite Weyl group, is `dim X_μ(b) + n (n + 1) / 2`. The empty locus has dimension `⊥`. -/
theorem iSup_dimension_wittIwahoriLocus (μ : Fin (n + 1) → ℤ) :
    ⨆ q : Perm (Fin (n + 1)) × Perm (Fin (n + 1)), dimension (wittIwahoriLocus.{w} r b
      (inr q.1 * inl (fun i ↦ .ofAdd (-μ i)) * inr q.2)).toFunctor =
    dimension (wittSphericalLocus.{w, u} r b μ).toFunctor + ((n + 1).choose 2 : ℕ) := by
  rw [← dimension_wittFlags_inf_preimage_wittSphericalLocus,
    dimension_wittFlags_inf_preimage (isFieldwiseEmbedding_wittSphericalLocus_ι b μ)]

/-- The dimension `dim X_μ(b) + n (n + 1) / 2` is attained by the locus `X_w(b)` of some `w` in the
double coset of the translation by `-μ` under the finite Weyl group. -/
theorem exists_dimension_wittIwahoriLocus_eq_add (μ : Fin (n + 1) → ℤ) :
    ∃ x y : Perm (Fin (n + 1)), dimension (wittIwahoriLocus.{w} r b
      (inr x * inl (fun i ↦ .ofAdd (-μ i)) * inr y)).toFunctor =
    dimension (wittSphericalLocus.{w, u} r b μ).toFunctor + ((n + 1).choose 2 : ℕ) := by
  rw [← iSup_dimension_wittIwahoriLocus]
  exact Prod.exists.1 (exists_eq_ciSup_of_finite (f := fun q : Perm (Fin (n + 1)) ×
    Perm (Fin (n + 1)) ↦ dimension (wittIwahoriLocus.{w} r b
      (inr q.1 * inl (fun i ↦ .ofAdd (-μ i)) * inr q.2)).toFunctor))

/-- **The bound by the spherical dimension.** For every element `w` of the Iwahori–Weyl group, with
translation part `a`, the dimension of `X_w(b)` is at most `dim X_{-a}(b) + n (n + 1) / 2`. -/
theorem dimension_wittIwahoriLocus_le_add
    (w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))) :
    dimension (wittIwahoriLocus.{w} r b w).toFunctor ≤
      dimension (wittSphericalLocus.{w, u} r b fun i ↦ -(w.left i).toAdd).toFunctor +
        ((n + 1).choose 2 : ℕ) := by
  rw [← iSup_dimension_wittIwahoriLocus]
  refine le_iSup_of_le (1, w.right) (le_of_eq ?_)
  simp only [map_one, one_mul, neg_neg, ofAdd_toAdd, inl_left_mul_inr_right]

end Spherical

end TauCeti.ADLV
