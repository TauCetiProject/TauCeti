/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Submersion.EhresmannConnection.Equivariant
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import Mathlib.Topology.Homotopy.Contractible
import TauCeti.Geometry.Manifold.FiberProduct.Submersion
import TauCeti.Geometry.Manifold.IntegralCurve.Prod
import TauCeti.Geometry.Manifold.SmoothApprox.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Topology.Maps.Proper.Basic

/-!
# Equivariant trivialization of a proper submersion over a contractible base

Let a compact group `G` act smoothly on the total space of a proper smooth submersion `f : P → B`,
preserving `f`, and let the fibre over a point `b₀` be presented by a `G`-equivariant smooth
embedding `i₀ : P₀ → P`. If `B` is contractible, `f` is equivariantly trivial: there is a
diffeomorphism

`Θ : P₀ × B ≃ P`, with `f (Θ (p, b)) = b`, `Θ (p, b₀) = i₀ p` and `Θ (g • p, b) = g • Θ (p, b)`.

Let `k : B × ℝ → B` be a smooth homotopy from the constant map at `b₀` to the identity. The
pullback `Q = {(x, b, t) | f x = k (b, t)}` is a manifold, and its projection to `B × ℝ` is again an
invariant proper submersion. Translation in `t` is the flow of the complete field `∂_t`, so it is
covered by an equivariant flow `ψ` on `Q`
(`Manifold.IsSubmersion.exists_equivariant_flow_semiconj`). Its time-one map carries the part of `Q`
over `B × {0}`, which is `f⁻¹(b₀) × B`, onto the part over `B × {1}`, which is `P`. Composing with a
diffeomorphism of `P₀` makes the resulting trivialization equal to `i₀` over `b₀`.

A contractible manifold with a smooth embedding into a finite-dimensional vector space has such a
homotopy `k`, by smooth approximation. This covers every contractible open subset `U` of a
vector space `V`, and gives the trivialization of a map `f : M → V` over a contractible open set
of regular values over which it is proper.

## Main results

* `Manifold.IsSubmersion.exists_equivariant_diffeomorph_prod_of_contraction`: the trivialization
  over a base with a smooth contraction to `b₀`.
* `Manifold.IsSubmersion.exists_equivariant_diffeomorph_prod_of_contractibleSpace`: the
  trivialization over a contractible embedded base.
* `ContMDiff.exists_equivariant_diffeomorph_prod_preimage`: the trivialization of a map to a vector
  space over a contractible open set of regular values.

## References

* C. Ehresmann, *Les connexions infinitésimales dans un espace fibré différentiable*, Colloque de
  topologie (espaces fibrés), Bruxelles (1950), 29–55.
* G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press (1972),
  Chapter II, Section 7 (the equivariant covering homotopy theorem).
-/

public section

noncomputable section

open Set Function Bundle Module TopologicalSpace
open scoped Manifold ContDiff

namespace Manifold.IsSubmersion

open TauCeti TauCeti.Manifold

section Translation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [T2Space Q] [SigmaCompactSpace Q]
  [IsManifold I ∞ Q] [BoundarylessManifold I Q]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [T2Space N] [IsManifold J ∞ N]
  [BoundarylessManifold J N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
  (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [ChartedSpace H' G] [IsManifold I' ∞ G] [MulAction G Q] [ContMDiffSMul I' I ∞ G Q]
  {f : Q → N × ℝ}

include I'

/-- **Translation in time is covered by an equivariant flow.** Let a compact group `G` act smoothly
on the total space of a proper smooth submersion `f : Q → N × ℝ`, preserving `f`. Then there is a
smooth flow `ψ` on `Q` commuting with `G` such that `f (ψ_t x) = (n, s + t)` when `f x = (n, s)`. -/
theorem exists_equivariant_flow_apply_eq_add (hf : IsSubmersion I (J.prod 𝓘(ℝ)) ∞ f)
    (hfp : IsProperMap f) (hfG : ∀ (g : G) x, f (g • x) = f x) :
    ∃ ψ : Flow ℝ Q, ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × Q ↦ ψ p.1 p.2) ∧
      (∀ t x, f (ψ t x) = ((f x).1, (f x).2 + t)) ∧ ∀ (g : G) t x, ψ t (g • x) = g • ψ t x := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  -- The vector field `∂_t` on `N × ℝ`, whose integral curves are the vertical lines.
  let Y : Π t : ℝ, TangentSpace 𝓘(ℝ) t := fun _ ↦ (1 : ℝ)
  let X := prodVectorField (0 : Π b : N, TangentSpace J b) Y
  have hY : CMDiff ∞ (T% Y) := contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
  have hX : CMDiff ∞ (T% X) :=
    contMDiff_prodVectorField (contMDiff_zeroSection ℝ (TangentSpace J)) hY
  have hγ (b : N × ℝ) : IsMIntegralCurve (fun s ↦ (b.1, b.2 + s)) X := by
    refine isMIntegralCurve_prodVectorField_iff.2 ⟨isMIntegralCurve_const rfl, ?_⟩
    refine isMIntegralCurve_iff_isIntegralCurve.2 fun s ↦ ?_
    simpa using (hasDerivAt_id s).const_add b.2
  have hXc : IsCompleteVectorField X :=
    isCompleteVectorField_of_forall_exists_isMIntegralCurve fun b ↦ ⟨_, by simp, hγ b⟩
  obtain ⟨ψ, hψ, hψf, hψG⟩ := hf.exists_equivariant_flow_semiconj I' G hfp hfG hX hXc
  refine ⟨ψ, hψ, fun t x ↦ ?_, hψG⟩
  rw [hψf]
  simpa using flowOf_eq_of_isMIntegralCurve (hX.of_le (by simp)) (hγ (f x)) t

end Translation

section Trivialization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [T2Space P] [IsManifold I ∞ P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace K B] [T2Space B] [SigmaCompactSpace B]
  [IsManifold J ∞ B]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
  (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [ChartedSpace H' G] [IsManifold I' ∞ G] [MulAction G P] [ContMDiffSMul I' I ∞ G P]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {P₀ : Type*} [TopologicalSpace P₀] [ChartedSpace H₀ P₀] [MulAction G P₀]
  {f : P → B} {b₀ : B} {i₀ : P₀ → P}

include I'

/-- **Transport along a homotopy.** The pullback of a proper `G`-invariant submersion `f : P → B`
along a smooth homotopy `k : B × ℝ → B` carries a smooth equivariant flow covering translation in
time. The action of `G` on the pullback is spelled out: `q'` is the translate of `q` by `g`. -/
private theorem exists_equivariant_flow_pullback (hf : IsSubmersion I J ∞ f)
    (hfp : IsProperMap f) (hfG : ∀ (g : G) x, f (g • x) = f x)
    {k : B × ℝ → B} (hk : ContMDiff (J.prod 𝓘(ℝ)) J ∞ k) :
    letI := transverseFiberProductChartedSpace (by simp) hf.contMDiff hk
      fun q _ ↦ transverse_of_isSubmersion_left (by simp) hf q
    ∃ ψ : Flow ℝ {q : P × (B × ℝ) // f q.1 = k q.2},
      (∀ t, ContMDiff 𝓘(ℝ, Fin (finrank ℝ E + finrank ℝ (F × ℝ) - finrank ℝ F) → ℝ)
        𝓘(ℝ, Fin (finrank ℝ E + finrank ℝ (F × ℝ) - finrank ℝ F) → ℝ) ∞ (ψ t)) ∧
      (∀ t q, (ψ t q).val.2 = (q.val.2.1, q.val.2.2 + t)) ∧
      ∀ (g : G) t q q', q'.val = (g • q.val.1, q.val.2) →
        (ψ t q').val.1 = g • (ψ t q).val.1 := by
  let Q := {q : P × (B × ℝ) // f q.1 = k q.2}
  have htr (q : P × (B × ℝ)) (_ : f q.1 = k q.2) :=
    transverse_of_isSubmersion_left (IY := J.prod 𝓘(ℝ)) (g := k) (by simp : (1 : ℕ∞ω) ≤ ∞) hf q
  let := transverseFiberProductChartedSpace (by simp) hf.contMDiff hk htr
  have := isManifold_transverseFiberProduct (by simp) hf.contMDiff hk htr
  have hval := isSmoothEmbedding_coe_transverseFiberProduct (by simp) hf.contMDiff hk htr
  have hπ := isSubmersion_snd_transverseFiberProduct (by simp) hf.contMDiff hk htr hf
  have hπp : IsProperMap fun q : Q ↦ q.val.2 := hfp.pullback_snd hk.continuous
  have : SigmaCompactSpace Q := hπp.sigmaCompactSpace
  let : MulAction G Q :=
    { smul g q := ⟨(g • q.val.1, q.val.2), (hfG g _).trans q.property⟩
      one_smul q := Subtype.ext (Prod.ext (one_smul G q.val.1) rfl)
      mul_smul g h q := Subtype.ext (Prod.ext (mul_smul g h q.val.1) rfl) }
  have : ContMDiffSMul I' 𝓘(ℝ, _) ∞ G Q :=
    ⟨hval.contMDiff_iff_comp.2 <| (contMDiff_fst.smul (hval.contMDiff.fst.comp contMDiff_snd)
      ).prodMk (hval.contMDiff.snd.comp contMDiff_snd)⟩
  obtain ⟨ψ, hψ, hψπ, hψG⟩ := hπ.exists_equivariant_flow_apply_eq_add I' G hπp fun g q ↦ rfl
  refine ⟨ψ, fun t ↦ hψ.comp (contMDiff_const.prodMk contMDiff_id), hψπ, fun g t q q' hq ↦ ?_⟩
  obtain rfl : q' = g • q := Subtype.ext hq
  exact congrArg (fun q : Q ↦ q.val.1) (hψG g t q)

/-- A trivialization over a base which contracts smoothly to `b₀`, not yet normalized to be the
given embedding on the fibre over `b₀`. -/
private theorem exists_equivariant_diffeomorph_prod_aux (hf : IsSubmersion I J ∞ f)
    (hfp : IsProperMap f) (hfG : ∀ (g : G) x, f (g • x) = f x)
    {k : B × ℝ → B} (hk : ContMDiff (J.prod 𝓘(ℝ)) J ∞ k) (hk₀ : ∀ b, k (b, 0) = b₀)
    (hk₁ : ∀ b, k (b, 1) = b) (hi₀ : IsSmoothEmbedding I₀ I ∞ i₀)
    (hi₀G : ∀ (g : G) p, i₀ (g • p) = g • i₀ p) (hi₀f : range i₀ = f ⁻¹' {b₀}) :
    ∃ Θ : (P₀ × B) ≃ₘ⟮I₀.prod J, I⟯ P,
      (∀ z, f (Θ z) = z.2) ∧ ∀ (g : G) p b, Θ (g • p, b) = g • Θ (p, b) := by
  let Q := {q : P × (B × ℝ) // f q.1 = k q.2}
  let := transverseFiberProductChartedSpace (by simp) hf.contMDiff hk
    fun q _ ↦ transverse_of_isSubmersion_left (by simp) hf q
  have hval := isSmoothEmbedding_coe_transverseFiberProduct (by simp) hf.contMDiff hk
    fun q _ ↦ transverse_of_isSubmersion_left (by simp) hf q
  obtain ⟨ψ, hψt, hψπ, hψG⟩ := hf.exists_equivariant_flow_pullback I' G hfp hfG hk
  have hf₀ (p : P₀) : f (i₀ p) = b₀ := hi₀f.subset (mem_range_self p)
  -- In the pullback `Q` of `f` along `k`, the fibre over `(b, 0)` is `f⁻¹(b₀)` and the fibre over
  -- `(b, 1)` is `f⁻¹(b)`. `Θ` flows the first onto the second for unit time.
  let q₀ (z : P₀ × B) : Q := ⟨(i₀ z.1, z.2, 0), (hf₀ _).trans (hk₀ _).symm⟩
  let q₁ (x : P) : Q := ⟨(x, f x, 1), (hk₁ _).symm⟩
  have hq₀ : ContMDiff (I₀.prod J) 𝓘(ℝ, _) ∞ q₀ := hval.contMDiff_iff_comp.2 <|
    (hi₀.contMDiff.comp contMDiff_fst).prodMk (contMDiff_snd.prodMk contMDiff_const)
  have hq₁ : ContMDiff I 𝓘(ℝ, _) ∞ q₁ := hval.contMDiff_iff_comp.2 <|
    contMDiff_id.prodMk (hf.contMDiff.prodMk contMDiff_const)
  have hback (x : P) : (ψ (-1) (q₁ x)).val.2 = (f x, 0) := by simp [hψπ, q₁]
  have hfwd (z : P₀ × B) : (ψ 1 (q₀ z)).val.2 = (z.2, 1) := by simp [hψπ, q₀]
  have hfΘ (z : P₀ × B) : f (ψ 1 (q₀ z)).val.1 = z.2 := by
    rw [(ψ 1 (q₀ z)).property, hfwd, hk₁]
  have hex (x : P) : ∃ p, i₀ p = (ψ (-1) (q₁ x)).val.1 := by
    rw [← mem_range, hi₀f, mem_preimage, (ψ (-1) (q₁ x)).property, hback, hk₀]
    exact mem_singleton _
  choose r hr using hex
  have hq₁Θ (z : P₀ × B) : q₁ (ψ 1 (q₀ z)).val.1 = ψ 1 (q₀ z) :=
    Subtype.ext (Prod.ext rfl ((congrArg (·, (1 : ℝ)) (hfΘ z)).trans (hfwd z).symm))
  have hq₀r (x : P) : q₀ (r x, f x) = ψ (-1) (q₁ x) :=
    Subtype.ext (Prod.ext (hr x) (hback x).symm)
  refine ⟨{ toFun z := (ψ 1 (q₀ z)).val.1
            invFun x := (r x, f x)
            left_inv z := Prod.ext (hi₀.isEmbedding.injective ?_) (hfΘ z)
            right_inv x := ?_
            contMDiff_toFun := hval.contMDiff.fst.comp ((hψt 1).comp hq₀)
            contMDiff_invFun := ContMDiff.prodMk (hi₀.contMDiff_iff_comp.2 ?_) hf.contMDiff },
    hfΘ, fun g p b ↦ hψG g 1 _ _ (Prod.ext (hi₀G g p) rfl)⟩
  · rw [hr, hq₁Θ, ← ψ.map_add, neg_add_cancel, ψ.map_zero_apply]
  · -- The coercion of the structure literal applies its `toFun` to `(r x, f x)`.
    change (ψ 1 (q₀ (r x, f x))).val.1 = x
    rw [hq₀r, ← ψ.map_add, add_neg_cancel, ψ.map_zero_apply]
  · rw [show i₀ ∘ r = fun x ↦ (ψ (-1) (q₁ x)).val.1 from funext hr]
    exact hval.contMDiff.fst.comp ((hψt (-1)).comp hq₁)

/-- **Equivariant trivialization over a smoothly contracted base.** Let a compact group `G` act
smoothly on the total space of a proper smooth submersion `f : P → B`, preserving `f`, let
`k : B × ℝ → B` be smooth with `k (b, 0) = b₀` and `k (b, 1) = b`, and let the fibre `f⁻¹(b₀)` be
the image of a `G`-equivariant smooth embedding `i₀ : P₀ → P`. Then there is a diffeomorphism
`Θ : P₀ × B ≃ P` over `B`, equivariant for the action of `G` on `P₀`, which is `i₀` over `b₀`. -/
theorem exists_equivariant_diffeomorph_prod_of_contraction (hf : IsSubmersion I J ∞ f)
    (hfp : IsProperMap f) (hfG : ∀ (g : G) x, f (g • x) = f x)
    {k : B × ℝ → B} (hk : ContMDiff (J.prod 𝓘(ℝ)) J ∞ k) (hk₀ : ∀ b, k (b, 0) = b₀)
    (hk₁ : ∀ b, k (b, 1) = b) (hi₀ : IsSmoothEmbedding I₀ I ∞ i₀)
    (hi₀G : ∀ (g : G) p, i₀ (g • p) = g • i₀ p) (hi₀f : range i₀ = f ⁻¹' {b₀}) :
    ∃ Θ : (P₀ × B) ≃ₘ⟮I₀.prod J, I⟯ P, (∀ z, f (Θ z) = z.2) ∧ (∀ p, Θ (p, b₀) = i₀ p) ∧
      ∀ (g : G) p b, Θ (g • p, b) = g • Θ (p, b) := by
  obtain ⟨Θ, hΘf, hΘG⟩ :=
    hf.exists_equivariant_diffeomorph_prod_aux I' G hfp hfG hk hk₀ hk₁ hi₀ hi₀G hi₀f
  have hf₀ (p : P₀) : f (i₀ p) = b₀ := hi₀f.subset (mem_range_self p)
  have hsymm (x : P) : Θ ((Θ.symm x).1, f x) = x := by
    rw [← congrArg f (Θ.apply_symm_apply x), hΘf]
    exact Θ.apply_symm_apply x
  -- The fibre over `b₀` is reached both by `i₀` and by `Θ`; `s` and `t` compare the two.
  let s (p : P₀) : P₀ := (Θ.symm (i₀ p)).1
  have hs (p : P₀) : Θ (s p, b₀) = i₀ p := by rw [← hf₀ p]; exact hsymm (i₀ p)
  have hex (p : P₀) : ∃ q, i₀ q = Θ (p, b₀) := by
    rw [← mem_range, hi₀f, mem_preimage, hΘf]
    exact mem_singleton _
  choose t ht using hex
  have hst (p : P₀) : s (t p) = p :=
    congrArg Prod.fst (Θ.injective ((hs (t p)).trans (ht p)))
  have hts (p : P₀) : t (s p) = p := hi₀.isEmbedding.injective ((ht (s p)).trans (hs p))
  have hsm : ContMDiff I₀ I₀ ∞ s := contMDiff_fst.comp (Θ.symm.contMDiff.comp hi₀.contMDiff)
  have htm : ContMDiff I₀ I₀ ∞ t := hi₀.contMDiff_iff_comp.2 <| by
    rw [show i₀ ∘ t = fun p ↦ Θ (p, b₀) from funext ht]
    exact Θ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  let S : P₀ ≃ₘ⟮I₀, I₀⟯ P₀ :=
    { toFun := s, invFun := t, left_inv := hts, right_inv := hst
      contMDiff_toFun := hsm, contMDiff_invFun := htm }
  refine ⟨(S.prodCongr (Diffeomorph.refl J B ∞)).trans Θ, fun z ↦ hΘf _, hs, fun g p b ↦ ?_⟩
  have hsG : s (g • p) = g • s p := congrArg Prod.fst <|
    Θ.injective (a₁ := (s (g • p), b₀)) (a₂ := (g • s p, b₀)) <|
      ((hs _).trans (hi₀G g p)).trans ((congrArg (g • ·) (hs p)).symm.trans (hΘG g _ _).symm)
  exact (congrArg (fun q ↦ Θ (q, b)) hsG).trans (hΘG g (s p) b)

/-- **Equivariant trivialization over a contractible base.** Let a compact group `G` act smoothly on
the total space of a proper smooth submersion `f : P → B`, preserving `f`, where `B` is contractible
and has a smooth embedding `e` into a finite-dimensional vector space, and let the fibre `f⁻¹(b₀)`
be the image of a `G`-equivariant smooth embedding `i₀ : P₀ → P`. Then there is a diffeomorphism
`Θ : P₀ × B ≃ P` over `B`, equivariant for the action of `G` on `P₀`, which is `i₀` over `b₀`. -/
theorem exists_equivariant_diffeomorph_prod_of_contractibleSpace [ContractibleSpace B]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (e : SmoothEmbedding J 𝓘(ℝ, V) ∞ B V) (hf : IsSubmersion I J ∞ f)
    (hfp : IsProperMap f) (hfG : ∀ (g : G) x, f (g • x) = f x)
    (hi₀ : IsSmoothEmbedding I₀ I ∞ i₀)
    (hi₀G : ∀ (g : G) p, i₀ (g • p) = g • i₀ p) (hi₀f : range i₀ = f ⁻¹' {b₀}) :
    ∃ Θ : (P₀ × B) ≃ₘ⟮I₀.prod J, I⟯ P, (∀ z, f (Θ z) = z.2) ∧ (∀ p, Θ (p, b₀) = i₀ p) ∧
      ∀ (g : G) p b, Θ (g • p, b) = g • Θ (p, b) := by
  obtain ⟨b₁, hb₁⟩ := id_nullhomotopic B
  have hh : (ContinuousMap.const B b₀).Homotopic (ContinuousMap.id B) :=
    (ContinuousMap.homotopic_const_iff.2 (PathConnectedSpace.joined b₀ b₁)).trans hb₁.symm
  obtain ⟨k, hk, hk₀, hk₁⟩ := e.exists_contMDiff_homotopy (I := J) ⊤
    (f₀ := ContinuousMap.const B b₀) (f₁ := ContinuousMap.id B) contMDiff_const contMDiff_id hh
  exact hf.exists_equivariant_diffeomorph_prod_of_contraction I' G hfp hfG hk hk₀ hk₁ hi₀ hi₀G hi₀f

end Trivialization

end Manifold.IsSubmersion

namespace TauCeti

open _root_.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
  (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [ChartedSpace H' G] [IsManifold I' ∞ G] [MulAction G M] [ContMDiffSMul I' I ∞ G M]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {P₀ : Type*} [TopologicalSpace P₀] [ChartedSpace H₀ P₀] [MulAction G P₀]
  {f : M → V} {U : Opens V} {c₀ : U} {i₀ : P₀ → M}

include I'

/-- **Equivariant trivialization over a contractible open set of regular values.** Let a compact
group `G` act smoothly on `M`, let `f : M → V` be a smooth `G`-invariant map to a finite-dimensional
vector space, and let `U` be a contractible open subset of `V` such that `f` is proper over `U` and
every point of `f⁻¹(U)` is a regular point of `f`. Let the level `f⁻¹(c₀)`, with `c₀ ∈ U`, be the
image of a `G`-equivariant smooth embedding `i₀ : P₀ → M`. Then there is a diffeomorphism
`Θ : P₀ × U ≃ f⁻¹(U)` with `f (Θ (p, c)) = c`, `Θ (p, c₀) = i₀ p` and
`Θ (g • p, c) = g • Θ (p, c)`. -/
theorem _root_.ContMDiff.exists_equivariant_diffeomorph_prod_preimage [ContractibleSpace U]
    (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) (hfp : IsProperMap ((U : Set V).restrictPreimage f))
    (hfG : ∀ (g : G) x, f (g • x) = f x) (hreg : ∀ x, f x ∈ U → IsRegularPoint I 𝓘(ℝ, V) f x)
    (hi₀ : IsSmoothEmbedding I₀ I ∞ i₀) (hi₀G : ∀ (g : G) p, i₀ (g • p) = g • i₀ p)
    (hi₀f : range i₀ = f ⁻¹' {(c₀ : V)}) :
    ∃ Θ : (P₀ × U) ≃ₘ⟮I₀.prod 𝓘(ℝ, V), I⟯ (⟨f ⁻¹' U, U.isOpen.preimage hf.continuous⟩ : Opens M),
      (∀ z, f (Θ z) = z.2) ∧ (∀ p, (Θ (p, c₀) : M) = i₀ p) ∧
      ∀ (g : G) p c, (Θ (g • p, c) : M) = g • (Θ (p, c) : M) := by
  have : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let W : Opens M := ⟨f ⁻¹' U, U.isOpen.preimage hf.continuous⟩
  let fU : W → U := (U : Set V).restrictPreimage f
  have hfU : ContMDiff I 𝓘(ℝ, V) ∞ fU := hf.restrictPreimage U
  have hsub : IsSubmersion I 𝓘(ℝ, V) ∞ fU :=
    (hfU.isSubmersionOfComplement_of_surjective_mfderiv (by simp) fun x w ↦
      let ⟨v, hv⟩ := isRegularPoint_iff.1 (hreg x x.property) w
      ⟨v, (Manifold.mfderiv_restrictPreimage_apply hf.continuous U (x := x) v).trans hv⟩
      ).isSubmersion
  -- `W` is stable under `G`, and carries the restricted action.
  let : MulAction G W :=
    { smul g x := ⟨g • (x : M), (congrArg (· ∈ U) (hfG g x)).mpr x.property⟩
      one_smul x := Subtype.ext (one_smul G (x : M))
      mul_smul g h x := Subtype.ext (mul_smul g h (x : M)) }
  have : ContMDiffSMul I' I ∞ G W := ⟨(ContMDiff.subtypeVal_comp_iff _ _).1 <|
    contMDiff_smul.comp (contMDiff_fst.prodMk (contMDiff_subtypeVal.comp contMDiff_snd))⟩
  have hi₀W (p : P₀) : i₀ p ∈ W := by
    have h : f (i₀ p) = c₀ := hi₀f.subset (mem_range_self p)
    exact (congrArg (· ∈ U) h).mpr c₀.property
  let j : P₀ → W := fun p ↦ ⟨i₀ p, hi₀W p⟩
  have hjf : range j = fU ⁻¹' {c₀} := by
    ext x
    have h : (x : M) ∈ range i₀ ↔ f x = c₀ := by rw [hi₀f, mem_preimage, mem_singleton_iff]
    exact ((exists_congr fun p ↦ Subtype.ext_iff (a1 := j p) (a2 := x)).trans h).trans
      (Subtype.ext_iff (a1 := fU x) (a2 := c₀)).symm
  obtain ⟨Θ, hΘf, hΘ₀, hΘG⟩ := hsub.exists_equivariant_diffeomorph_prod_of_contractibleSpace I' G
    (SmoothEmbedding.ofOpens U) hfp (fun g x ↦ Subtype.ext (hfG g x))
    (hi₀.codRestrict W hi₀W) (fun g p ↦ Subtype.ext (hi₀G g p)) hjf
  exact ⟨Θ, fun z ↦ congrArg Subtype.val (hΘf z), fun p ↦ congrArg Subtype.val (hΘ₀ p),
    fun g p c ↦ congrArg Subtype.val (hΘG g p c)⟩

end TauCeti
