/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Dimension.Basic
public import TauCeti.GroupTheory.TwistedConjClasses
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Iwahori
public import TauCeti.NumberTheory.HeckeStacks.ADLV.LatticeStratification
import TauCeti.NumberTheory.HeckeStacks.ADLV.FieldExtension

/-!
# The dimension of affine Deligne–Lusztig varieties for `GL_n`

Let `k` be a field, `p` a prime, `b` an element of `GL_n(W(k)[1/p])`, `σ` a power of the Witt vector
Frobenius and `μ` a cocharacter of `GL_n`. The affine Deligne–Lusztig varieties `X_μ(b)` and
`X_{≤μ}(b)` are the subfunctors `TauCeti.ADLV.wittSphericalLocus r b μ` and
`TauCeti.ADLV.wittBoundedSphericalLocus r b μ` of the functor of Witt vector lattices on perfect
`k`-algebras of characteristic `p`. This file studies their dimension, in the sense of
`TauCeti.FunctorOfPoints.Perfect.dimension`: the supremum of the transcendence degrees over `k` of
their points.

The inclusions of these loci, and of the strata of the superbasic locus, into the lattice functor
are fieldwise embeddings, because they are closed or locally closed. So the dimension is monotone
for inclusions, and it is the supremum of the dimensions of the members of a stratification. Since
the dimension only depends on points over perfect fields, translation by an element of
`GL_n(W(k)[1/p])` preserves it.

For the superbasic element `b` of slope `m / h` of `GL_h`, Viehmann's stratification by extended
semi-modules gives the dimension of `X_μ(b)` as the supremum of the dimensions of the strata of one
determinant component, which is a finite maximum if `m` is coprime to `h`.

At Iwahori level, for an element `w` of the Iwahori–Weyl group with monomial lift `m_w`, let
`X_w(b)` be the subfunctor `TauCeti.ADLV.wittIwahoriLocus r b w` of the affine flag variety. This
file gives a criterion for its dimension to be `⊥`, for those `w` for which nonemptiness of `X_w(b)`
means that `b` and `m_w` are `σ`-conjugate.

## Main results

* `TauCeti.ADLV.dimension_wittBoundedSphericalLocus_eq_iSup`: `dim X_{≤μ}(b)` is the supremum of
  the `dim X_ν(b)` for `ν` majorized by `μ`.
* `TauCeti.ADLV.dimension_wittSphericalLocus_twistedConj`: `dim X_μ(b)` only depends on the
  `σ`-conjugacy class of `b`.
* `TauCeti.ADLV.dimension_wittSphericalLocus_eq_bot_iff`: `dim X_μ(b) = ⊥` exactly when there are no
  affine Deligne–Lusztig points over perfect fields.
* `TauCeti.ADLV.dimension_wittIwahoriLocus_nonneg_iff_of_forall_nonempty_iff`: if nonemptiness of
  `X_w(b)` over algebraically closed fields means that `b` is `σ`-conjugate to `m_w`, then this
  condition over a single field determines whether `dim X_w(b)` is `⊥`.
* `TauCeti.ADLV.dimension_superbasicStratum_eq`: the dimension of the stratum of an extended
  semi-module is the same in every degree.
* `TauCeti.ADLV.dimension_wittSphericalLocus_wittSuperbasicElement`: for superbasic `b`,
  `dim X_μ(b)` is the supremum over the extended semi-modules of the dimensions of their strata.

## References

* [Vie06] E. Viehmann, *The dimension of some affine Deligne–Lusztig varieties*,
  Ann. Sci. École Norm. Sup. (4) 39 (2006), 513–526, §§3–4.
* [Zhu17] X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*,
  Ann. of Math. 185 (2017), 403–492, §3.1.
-/

public section

open CategoryTheory Matrix MonoidHom TauCeti.FunctorOfPoints.Perfect TauCeti.CommAlgCat
open scoped Pointwise

namespace TauCeti.ADLV

open AffineGrassmannian ProjectiveLattice

universe w u

variable {p : ℕ} [Fact p.Prime] {k : Type u}

local notation "𝕎" => WittVector p

/-! ### The strata are fieldwise embedded -/

section Embedding

variable [CommRing k] {n r : ℕ}

/-- The inclusion of the stratum of the extended semi-module `E` in degree `d` into the lattice
functor is a fieldwise embedding. -/
theorem isFieldwiseEmbedding_superbasicStratum_ι {h m : ℕ} [NeZero h] {μ : Fin h → ℕ} (d : ℤ)
    (E : ExtendedSemiModule m h μ) :
    IsFieldwiseEmbedding (superbasicStratum.{u, w} (p := p) r d E k).ι :=
  isFieldwiseEmbedding_ι_iff.2 fun {K L} hK hL φ Λ hΛ ↦ by
    let := hK.toField
    let := hL.toField
    have hφ := (map_mem_superbasicStratum_iff φ Λ).1 hΛ
    simpa using (map_mem_superbasicStratum_iff (d := d) (E := E) (r := r) (𝟙 K) Λ).2
      fun x _ ↦ hφ ⟨⊥, Subsingleton.elim _ _⟩

end Embedding

/-! ### Bounded and exact loci -/

variable [Field k] {n r : ℕ} {b : GL (Fin n) (Localization.Away (p : WittVector p k))}
  {μ : Fin n → ℤ}

/-- The dimension of `X_μ(b)` is at most that of `X_{≤μ}(b)`. -/
theorem dimension_wittSphericalLocus_le :
    dimension (wittSphericalLocus.{w, u} r b μ).toFunctor ≤
      dimension (wittBoundedSphericalLocus.{w, u} r b μ).toFunctor :=
  ((isFieldwiseEmbedding_wittSphericalLocus_ι b μ).homOfLe
    wittSphericalLocus_le_wittBoundedSphericalLocus).dimension_le

/-- The dimension of `X_{≤μ}(b)` is at most that of `X_{≤μ'}(b)` if `μ` is majorized by `μ'`. -/
theorem dimension_wittBoundedSphericalLocus_mono {μ' : Fin n → ℤ} (h : Majorizes μ μ') :
    dimension (wittBoundedSphericalLocus.{w, u} r b μ).toFunctor ≤
      dimension (wittBoundedSphericalLocus.{w, u} r b μ').toFunctor :=
  ((isFieldwiseEmbedding_wittBoundedSphericalLocus_ι b μ).homOfLe
    (wittBoundedSphericalLocus_mono h)).dimension_le

/-- **The dimension of the bounded locus.** The dimension of `X_{≤μ}(b)` is the supremum of the
dimensions of the exact loci `X_ν(b)`, for `ν` majorized by `μ`. -/
theorem dimension_wittBoundedSphericalLocus_eq_iSup :
    dimension (wittBoundedSphericalLocus.{w, u} r b μ).toFunctor =
      ⨆ ν : {ν : Fin n → ℤ // Majorizes ν μ},
        dimension (wittSphericalLocus.{w, u} r b ν.val).toFunctor := by
  refine dimension_toFunctor_eq_iSup
    (fun ν ↦ isFieldwiseEmbedding_wittSphericalLocus_ι b ν.val)
    (fun ν ↦ wittSphericalLocus_le_wittBoundedSphericalLocus.trans
      (wittBoundedSphericalLocus_mono ν.property)) fun K hK ↦ ?_
  obtain ⟨K, _, _, _, _, _, rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hK
  rw [Set.iUnion_subtype]
  exact wittBoundedSphericalLocus_obj_field_eq_biUnion.le

/-! ### Translation -/

/-- If translation by `g ∈ GL_n(W(k)[1/p])` identifies the lattices in `S` with the lattices in `T`,
then the loci `S` and `T` have the same dimension. Only points over perfect fields matter. -/
theorem dimension_eq_of_smul_mem_iff (g : GL (Fin n) (Localization.Away (p : 𝕎 k)))
    {S T : Subfunctor (perfectAlgebraWittLatticeFunctor.{u, w} p n k)}
    (h : ∀ (K : PerfectFpAlgCat.{w} p k) (_ : IsField K.obj) (Λ : ProjectiveLattice (𝕎 K.obj)
      (Localization.Away (p : 𝕎 K.obj)) (Fin n → Localization.Away (p : 𝕎 K.obj))),
        wittMapGL K.obj g • Λ ∈ T.obj K ↔ Λ ∈ S.obj K) :
    dimension S.toFunctor = dimension T.toFunctor := by
  let e (K : PerfectFpAlgCat.{w} p k) (hK : IsField K.obj) :
      S.toFunctor.obj K ≃ T.toFunctor.obj K :=
    (MulAction.toPerm (β := ProjectiveLattice (𝕎 K.obj) (Localization.Away (p : 𝕎 K.obj))
      (Fin n → Localization.Away (p : 𝕎 K.obj))) (wittMapGL K.obj g)).subtypeEquiv fun Λ ↦ by
        rw [MulAction.toPerm_apply, h K hK]
  have he (K : PerfectFpAlgCat.{w} p k) (hK : IsField K.obj) (Λ : ProjectiveLattice (𝕎 K.obj)
      (Localization.Away (p : 𝕎 K.obj)) (Fin n → Localization.Away (p : 𝕎 K.obj)))
      (hΛ : Λ ∈ S.obj K) : (e K hK ⟨Λ, hΛ⟩).val = wittMapGL K.obj g • Λ :=
    congrArg Subtype.val (Equiv.subtypeEquiv_apply _ _ _)
  refine dimension_eq_of_equiv e fun K L hK hL φ ⟨Λ, hΛ⟩ ↦ Subtype.ext ?_
  simp only [Subfunctor.toFunctor_map, TypeCat.ofHom_apply, he,
    perfectAlgebraWittLatticeFunctor_map_apply]
  rw [awayNatCastBaseChange_GL_smul, map_wittMapGL]

/-- The dimension of `X_{≤μ}(b)` does not change if `b` is replaced by a `σ`-conjugate
`h b σ(h)⁻¹`. -/
@[simp]
theorem dimension_wittBoundedSphericalLocus_twistedConj
    (h : GL (Fin n) (Localization.Away (p : 𝕎 k))) :
    dimension (wittBoundedSphericalLocus.{w, u} r
        (h * b * (wittFrobeniusGL p (Fin n) r k h)⁻¹) μ).toFunctor =
      dimension (wittBoundedSphericalLocus.{w, u} r b μ).toFunctor :=
  (dimension_eq_of_smul_mem_iff h fun _ _ _ ↦
    smul_mem_wittBoundedSphericalLocus_twistedConj_iff h).symm

/-- The dimension of `X_μ(b)` does not change if `b` is replaced by a `σ`-conjugate
`h b σ(h)⁻¹`. -/
@[simp]
theorem dimension_wittSphericalLocus_twistedConj
    (h : GL (Fin n) (Localization.Away (p : 𝕎 k))) :
    dimension (wittSphericalLocus.{w, u} r
        (h * b * (wittFrobeniusGL p (Fin n) r k h)⁻¹) μ).toFunctor =
      dimension (wittSphericalLocus.{w, u} r b μ).toFunctor :=
  (dimension_eq_of_smul_mem_iff h fun _ _ _ ↦
    smul_mem_wittSphericalLocus_twistedConj_iff h).symm

/-! ### Nonemptiness -/

/-- The dimension of `X_μ(b)` is `⊥` exactly when for every perfect field `K` over `k` there is no
affine Deligne–Lusztig point for `b` and `p^μ`, that is, no coset `g GL_n(W(K))` with
`g⁻¹ b σ(g) ∈ GL_n(W(K)) p^μ GL_n(W(K))`. -/
theorem dimension_wittSphericalLocus_eq_bot_iff :
    dimension (wittSphericalLocus.{w, u} r b μ).toFunctor = ⊥ ↔
      ∀ (K : Type w) [Field K] [CharP K p] [PerfectRing K p] [Algebra k K],
        affineDeligneLusztigPoints (wittFrobeniusGL p (Fin n) r K)
          (GeneralLinearGroup.map (algebraMap (𝕎 K) (Localization.Away (p : 𝕎 K)))).range
          (wittMapGL K b) (GeneralLinearGroup.diagonal fun i ↦
            (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 K))
              (p : 𝕎 K)).unit ^ μ i) = ∅ := by
  rw [dimension_eq_bot_iff]
  refine ⟨fun h K _ _ _ _ ↦ ?_, fun h K hK ↦ ⟨fun Λ ↦ ?_⟩⟩
  · have hK : CommAlgCat.isPerfectFpAlgebra p (CommAlgCat.of k K) :=
      CommAlgCat.isPerfectFpAlgebra_iff.2 ⟨inferInstance, CharP.cast_eq_zero K p⟩
    refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
    induction x using QuotientGroup.induction_on with | H g =>
    exact (h ⟨_, hK⟩ (Field.toIsField K)).false
      ⟨_, (smul_standard_mem_wittSphericalLocus_iff (hK := hK) g).2 hx⟩
  · obtain ⟨K, _, _, _, _, _, rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hK
    obtain ⟨(Λ : ProjectiveLattice (𝕎 K) (Localization.Away (p : 𝕎 K))
      (Fin n → Localization.Away (p : 𝕎 K))), hΛ⟩ := Λ
    obtain ⟨g, rfl⟩ := exists_GL_smul_standard_eq (Submonoid.powers (p : 𝕎 K)) Λ
    exact Set.eq_empty_iff_forall_notMem.1 (h K) _
      ((smul_standard_mem_wittSphericalLocus_iff g).1 hΛ)

/-- Let `X_w(b)` have a point over an algebraically closed field exactly when `b` is `σ`-conjugate
to the monomial lift `m_w` over this field. Let `K` be any algebraically closed extension field of
`k` of characteristic `p`. Then the dimension of `X_w(b)` is nonnegative if and only if `b` is
`σ`-conjugate to `m_w` over `K`. -/
theorem dimension_wittIwahoriLocus_nonneg_iff_of_forall_nonempty_iff
    {w : PermutationWreathProduct (Multiplicative ℤ) (Equiv.Perm (Fin n)) (Fin n)}
    (h : ∀ (K : Type w) [Field K] [IsAlgClosed K] [Algebra k K]
      (hK : CommAlgCat.isPerfectFpAlgebra p (.of k K)),
      ((wittIwahoriLocus.{w} r b w).obj ⟨.of k K, hK⟩).Nonempty ↔
        TwistedConjClasses.mk (wittFrobeniusGL p (Fin n) r K) (wittMapGL K b) =
          .mk _ (GeneralLinear.iwahoriWeylLift (IsLocalization.Away.algebraMap_isUnit
            (S := Localization.Away (p : 𝕎 K)) (p : 𝕎 K)).unit w))
    (K : Type w) [Field K] [IsAlgClosed K] [Algebra k K] [CharP K p] :
    0 ≤ dimension (wittIwahoriLocus.{w} r b w).toFunctor ↔
      TwistedConjClasses.mk (wittFrobeniusGL p (Fin n) r K) (wittMapGL K b) =
        .mk _ (GeneralLinear.iwahoriWeylLift (IsLocalization.Away.algebraMap_isUnit
          (S := Localization.Away (p : 𝕎 K)) (p : 𝕎 K)).unit w) := by
  have : CharP k p := (algebraMap k K).charP (algebraMap k K).injective p
  refine dimension_nonneg_iff.trans ⟨?_, fun hb ↦ ?_⟩
  · rintro ⟨L, hL, ⟨y⟩⟩
    obtain ⟨L, _, _, _, hL, y, -⟩ := (pointSet.mk hL y).exists_isAlgClosed_mk_eq_toENat_trdeg_eq
    have h := (h L hL).1 ⟨_, y.property⟩
    rw [← wittMapGL_iwahoriWeylLift k] at h ⊢
    exact (twistedConjClasses_mk_wittMapGL_eq_mk_wittMapGL_iff_of_isAlgClosed L K).1 h
  · have hK : CommAlgCat.isPerfectFpAlgebra p (.of k K) :=
      CommAlgCat.isPerfectFpAlgebra_of_perfectRing k K
    exact ⟨⟨.of k K, hK⟩, Field.toIsField K, ((h K hK).2 hb).to_subtype⟩

/-! ### The superbasic locus -/

section Superbasic

variable {h m : ℕ} [NeZero h] {μ : Fin h → ℕ}

/-- The dimension of the stratum of an extended semi-module `E` does not depend on the degree. -/
theorem dimension_superbasicStratum_eq (d d' : ℤ) (E : ExtendedSemiModule m h μ) :
    dimension (superbasicStratum.{u, w} (p := p) r d E k).toFunctor =
      dimension (superbasicStratum.{u, w} (p := p) r d' E k).toFunctor := by
  have H (d : ℤ) (n : ℕ) : dimension (superbasicStratum.{u, w} (p := p) r d E k).toFunctor =
      dimension (superbasicStratum.{u, w} (p := p) r (d + n) E k).toFunctor :=
    dimension_eq_of_smul_mem_iff (wittSuperbasicElement p h n k) fun K _ Λ ↦ by
      rw [wittMapGL_wittSuperbasicElement]
      exact wittSuperbasicElement_smul_mem_superbasicStratum_iff n
  wlog hd : d ≤ d' generalizing d d'
  · exact (this d' d (le_of_not_ge hd)).symm
  obtain ⟨n, rfl⟩ := Int.le.dest hd
  exact H d n

/-- **The dimension of the superbasic locus.** For the superbasic element `b` of slope `m / h`, the
dimension of `X_μ(b)` is the supremum over the extended semi-modules `E` for `μ` of the dimensions
of their strata in any fixed degree `d`. -/
theorem dimension_wittSphericalLocus_wittSuperbasicElement (d : ℤ) :
    dimension (wittSphericalLocus.{w, u} r (wittSuperbasicElement p h m k)
        (fun i ↦ (μ i : ℤ))).toFunctor =
      ⨆ E : ExtendedSemiModule m h μ,
        dimension (superbasicStratum.{u, w} (p := p) r d E k).toFunctor := by
  rw [dimension_toFunctor_eq_iSup
    (G := fun e : ℤ × ExtendedSemiModule m h μ ↦ superbasicStratum.{u, w} (p := p) r e.1 e.2 k)
    (fun e ↦ isFieldwiseEmbedding_superbasicStratum_ι e.1 e.2)
    (fun e ↦ superbasicStratum_le_wittSphericalLocus) fun K hK Λ hΛ ↦ ?_, iSup_prod]
  · simp only [dimension_superbasicStratum_eq _ d, ciSup_const]
  · obtain ⟨K, _, _, _, _, _, rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hK
    obtain ⟨E, hE⟩ := exists_mem_superbasicStratum_degree hΛ
    exact Set.mem_iUnion.2 ⟨(_, E), hE⟩

/-- If the set of extended semi-modules for `μ` is finite and nonempty, then in every degree `d` the
dimension of `X_μ(b)` is attained by one of the strata. For `m` coprime to `h` the set is finite, by
`TauCeti.finite_extendedSemiModule`. -/
theorem exists_dimension_superbasicStratum_eq [Finite (ExtendedSemiModule m h μ)]
    [Nonempty (ExtendedSemiModule m h μ)] (d : ℤ) :
    ∃ E : ExtendedSemiModule m h μ,
      dimension (superbasicStratum.{u, w} (p := p) r d E k).toFunctor =
        dimension (wittSphericalLocus.{w, u} r (wittSuperbasicElement p h m k)
          (fun i ↦ (μ i : ℤ))).toFunctor := by
  rw [dimension_wittSphericalLocus_wittSuperbasicElement d]
  exact exists_eq_ciSup_of_finite

end Superbasic

end TauCeti.ADLV
