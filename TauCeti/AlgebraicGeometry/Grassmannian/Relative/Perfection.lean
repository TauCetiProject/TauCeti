/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Limit
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Classified
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Smooth
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.Morphisms.Projective.Basic
public import TauCeti.AlgebraicGeometry.Schubert.RelativeFlag.BaseChange
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.LocallyConstantRank
import TauCeti.AlgebraicGeometry.Frobenius.Perfection.LineBundle
import TauCeti.AlgebraicGeometry.Frobenius.Perfection.VectorBundle
import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Comap.Basic
import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Plucker.Ample
import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Projective
import TauCeti.AlgebraicGeometry.Morphisms.Projective.Composition
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact

/-!
# Smooth projective models of perfected Grassmannian bundles

Let `S` be a quasi-compact quasi-separated scheme. A scheme `P` over `S` has a *smooth projective
model* if it is isomorphic over `S` to the perfection of a smooth projective `S`-scheme over `𝔽_p`.
This file shows that this property passes from `P` to the perfected relative Grassmannian
`G(k, E)^perf` of any vector bundle `E` on `P`, and hence holds for iterated bundles of perfected
Grassmannians.

If `P ≅ X^perf`, the vector bundle `E` need not be the pullback of a vector bundle on `X` along
`X^perf ⟶ X`. It is the pullback of a vector bundle `M` on `X` along the projection `X^perf ⟶ X` to
the `n`-th stage of the Frobenius tower, for some `n`
(`AlgebraicGeometry.Scheme.exists_pullback_fromPerfectionStage_iso_of_finiteLocallyFree`). Relative
Grassmannians commute with base change, perfections preserve cartesian squares, and the projection
becomes an isomorphism on perfections, so `G(k, E)^perf ≅ G(k, M)^perf` over the `n`-th stage.
The projection to the `n`-th stage differs from `X^perf ⟶ X` by the `n`-fold Frobenius. Composing
with the `n`-fold Frobenius of `G(k, E)^perf`, which is an isomorphism, gives an isomorphism
`G(k, E)^perf ≅ G(k, M)^perf` over `X`, although `E` itself need not be the pullback of a vector
bundle along `X^perf ⟶ X`.

The Demazure resolutions of Schubert varieties in the Witt vector affine Grassmannian are iterated
bundles of perfected Grassmannians. This is the step of Bhatt and Scholze which gives them smooth
projective models.

On such a tower the determinants of the universal quotients of the Grassmannian bundles, one for
each stage, pull back to line bundles on the top stage. Each of them is relatively ample for its own
stage, so their product is ample if the exponents of the lower stages are large enough compared to
those of the higher ones. The smooth projective model then has an ample line bundle which pulls back
to this product from some stage of the Frobenius tower. Here `S` can be any scheme: an ample
class on `F 0` forces the image of `X` in `S`, which is open and closed, to be quasi-compact and
quasi-separated.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isIso_perfection_pullbackGrassmannianHom`: the perfected relative
  Grassmannian does not change under base change along a morphism with invertible perfection.
* `AlgebraicGeometry.Scheme.exists_perfection_grassmannian_iso`: the perfected Grassmannian of a
  vector bundle on `X^perf` is, over `X`, that of a vector bundle on `X`.
* `AlgebraicGeometry.Scheme.exists_smooth_isProjective_perfection_grassmannian_iso`: if `P` has a
  smooth projective model over `S`, so does the perfected Grassmannian of a vector bundle on `P`.
* `AlgebraicGeometry.Scheme.exists_smooth_isProjective_perfection_iso_of_tower`: all stages of a
  finite tower of perfected Grassmannian bundles over a scheme with a smooth projective model have
  smooth projective models.
* `AlgebraicGeometry.Scheme.exists_smooth_isProjective_isAmple_det_of_tower`: weighted products of
  the determinants of the universal quotients on such a tower come from ample classes on a smooth
  projective model.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), 8.6 for the models and Lemma 8.9 for the weighted determinants.
-/

public section

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

open Modules

variable {p : ℕ} [Fact p.Prime]

/-- If `f : T ⟶ X` becomes an isomorphism on perfections, then so does the comparison
`G(k, f^* E) ⟶ G(k, E)` of relative Grassmannians. -/
theorem Hom.isIso_perfection_pullbackGrassmannianHom {T X : Scheme.{u}} (f : T ⟶ X)
    (E : X.Modules) [E.IsQuasicoherent] (k : ℕ) (hT : (p : Γ(T, ⊤)) = 0) (hX : (p : Γ(X, ⊤)) = 0)
    (hT' : (p : Γ(grassmannian ((Modules.pullback f).obj E) k, ⊤)) = 0)
    (hX' : (p : Γ(grassmannian E k, ⊤)) = 0) [IsIso (f.perfection p hT hX)] :
    IsIso ((f.pullbackGrassmannianHom E k).perfection p hT' hX') :=
  (isPullback_perfection p hT hX' (f.isPullback_pullbackGrassmannianHom E k) hT'
    hX).isIso_snd_of_isIso

variable {P X : Scheme.{u}} {hX : (p : Γ(X, ⊤)) = 0}

/-- **The perfected Grassmannian of a vector bundle on `X^perf` is that of a vector bundle on `X`.**
Let `X` be a quasi-compact quasi-separated scheme over `𝔽_p`, let `P ≅ X^perf` and let `E` be a
vector bundle on `P`. Then there is a vector bundle `M` on `X` with `G(k, E)^perf ≅ G(k, M)^perf`
over `X`. The bundle `E` itself need not be a pullback from `X`. -/
theorem exists_perfection_grassmannian_iso [CompactSpace X] [QuasiSeparatedSpace X]
    (e : P ≅ X.perfection p hX) (E : FiniteLocallyFreeSheaf P) (k : ℕ)
    (hE : (p : Γ(grassmannian E.obj k, ⊤)) = 0) :
    ∃ (M : FiniteLocallyFreeSheaf X) (hM : (p : Γ(grassmannian M.obj k, ⊤)) = 0)
      (φ : (grassmannian E.obj k).perfection p hE ≅ (grassmannian M.obj k).perfection p hM),
      φ.hom ≫ (grassmannian M.obj k).fromPerfection p hM ≫ grassmannianToBase M.obj k =
        (grassmannian E.obj k).fromPerfection p hE ≫ grassmannianToBase E.obj k ≫ e.hom ≫
          X.fromPerfection p hX := by
  obtain ⟨n, M, ⟨i⟩⟩ := exists_pullback_fromPerfectionStage_iso_of_finiteLocallyFree
    ((FiniteLocallyFreeSheaf.pullback e.inv).obj E)
  let f : P ⟶ X := e.hom ≫ X.fromPerfectionStage p hX n
  -- `E` is the pullback of `M` along `f`.
  let j : (FiniteLocallyFreeSheaf.pullback f).obj M ≅ E :=
    (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq (rfl : e.hom ≫ _ = f)).symm.app M ≪≫
      (FiniteLocallyFreeSheaf.pullback e.hom).mapIso i ≪≫
        (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq e.hom_inv_id).app E ≪≫
          (FiniteLocallyFreeSheaf.pullbackId P).app E
  let j' : (Modules.pullback f).obj M.obj ≅ E.obj :=
    ((FiniteLocallyFreeSheaf.pullbackCompιIso f).app M).symm ≪≫ (ObjectProperty.ι _).mapIso j
  have hP := natCast_eq_zero_of_hom e.hom (X.natCast_perfection_eq_zero p hX)
  have hM := natCast_eq_zero_of_hom (grassmannianToBase M.obj k) hX
  have hf := natCast_eq_zero_of_hom (grassmannianToBase ((Modules.pullback f).obj M.obj) k) hP
  have : IsIso (f.perfection p hP hX) := by
    rw [Hom.perfection_comp]
    infer_instance
  have := f.isIso_perfection_pullbackGrassmannianHom M.obj k hP hX hf hM
  -- The isomorphism of perfected Grassmannians induced by `j'` and `f` lies over `f`. Composing it
  -- with the `n`-fold Frobenius replaces `f` by the structure morphism `P ⟶ X`.
  have hG := (grassmannian E.obj k).natCast_perfection_eq_zero p hE
  refine ⟨M, hM, asIso (((grassmannian E.obj k).perfection p hE).iterateFrobenius p hG n) ≪≫
    asIso ((j'.hom.grassmannianComap k).perfection p hE hf) ≪≫
    asIso ((f.pullbackGrassmannianHom M.obj k).perfection p hf hM), ?_⟩
  have hφ : ((grassmannian E.obj k).fromPerfection p hE ≫ grassmannianToBase E.obj k ≫ e.hom) ≫
      (X.perfection p hX).iterateFrobenius p (X.natCast_perfection_eq_zero p hX) n =
      ((grassmannian E.obj k).perfection p hE).iterateFrobenius p hG n ≫
        (grassmannian E.obj k).fromPerfection p hE ≫ grassmannianToBase E.obj k ≫ e.hom :=
    (iterateFrobenius_naturality hG (X.natCast_perfection_eq_zero p hX) _ n).symm
  simp [f, ← reassoc_of% hφ]

variable {S : Scheme.{u}} [CompactSpace S] [QuasiSeparatedSpace S] (x : X ⟶ S) [Smooth x]
  [IsProjective x]

/-- **The perfected Grassmannian of a vector bundle over a scheme with a smooth projective model has
a smooth projective model.** Let `X` be a smooth projective scheme over a quasi-compact
quasi-separated scheme `S`, with `p = 0` on `X`, let `P ≅ X^perf`, and let `E` be a vector bundle on
`P`. Then `G(k, E)^perf` is isomorphic over `S` to the perfection of a smooth projective
`S`-scheme. -/
theorem exists_smooth_isProjective_perfection_grassmannian_iso (e : P ≅ X.perfection p hX)
    (E : FiniteLocallyFreeSheaf P) (k : ℕ) (hE : (p : Γ(grassmannian E.obj k, ⊤)) = 0) :
    ∃ (Y : Scheme.{u}) (y : Y ⟶ S) (_ : Smooth y) (_ : IsProjective y) (hY : (p : Γ(Y, ⊤)) = 0)
      (φ : (grassmannian E.obj k).perfection p hE ≅ Y.perfection p hY),
      φ.hom ≫ Y.fromPerfection p hY ≫ y =
        (grassmannian E.obj k).fromPerfection p hE ≫ grassmannianToBase E.obj k ≫ e.hom ≫
          X.fromPerfection p hX ≫ x := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace x
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated x
  obtain ⟨M, hM, φ, hφ⟩ := exists_perfection_grassmannian_iso e E k hE
  exact ⟨_, grassmannianToBase M.obj k ≫ x, inferInstance, inferInstance, hM, φ, by
    rw [reassoc_of% hφ]⟩

/-- **An iterated perfected Grassmannian bundle has a smooth projective model.** Let `S` be a
quasi-compact quasi-separated scheme and let `P 0, …, P n` be schemes over `S` such that `P 0` is
isomorphic over `S` to the perfection of a smooth projective `S`-scheme `X`, for instance to
`S^perf`, and, for `i < n`, `P (i + 1)` is the perfection of the Grassmannian of rank-`k i`
quotients of a vector bundle `E i` on `P i`. Then every `P m` is isomorphic over `S` to the
perfection of a smooth projective `S`-scheme. -/
theorem exists_smooth_isProjective_perfection_iso_of_tower {n : ℕ} (P : Fin (n + 1) → Scheme.{u})
    (s : ∀ i, P i ⟶ S) (e₀ : P 0 ≅ X.perfection p hX)
    (he₀ : e₀.hom ≫ X.fromPerfection p hX ≫ x = s 0)
    (E : ∀ i : Fin n, FiniteLocallyFreeSheaf (P i.castSucc)) (k : Fin n → ℕ)
    (hE : ∀ i, (p : Γ(grassmannian (E i).obj (k i), ⊤)) = 0)
    (e : ∀ i, P i.succ ≅ (grassmannian (E i).obj (k i)).perfection p (hE i))
    (he : ∀ i, (e i).hom ≫ (grassmannian (E i).obj (k i)).fromPerfection p (hE i) ≫
      grassmannianToBase (E i).obj (k i) ≫ s i.castSucc = s i.succ) (m : Fin (n + 1)) :
    ∃ (Y : Scheme.{u}) (y : Y ⟶ S) (_ : Smooth y) (_ : IsProjective y) (hY : (p : Γ(Y, ⊤)) = 0)
      (φ : P m ≅ Y.perfection p hY), φ.hom ≫ Y.fromPerfection p hY ≫ y = s m := by
  induction m using Fin.induction with
  | zero => exact ⟨X, x, inferInstance, inferInstance, hX, e₀, he₀⟩
  | succ m ih =>
    obtain ⟨Y, y, _, _, hY, φ, hφ⟩ := ih
    obtain ⟨Z, z, hz, hz', hZ, ψ, hψ⟩ :=
      exists_smooth_isProjective_perfection_grassmannian_iso y φ (E m) (k m) (hE m)
    refine ⟨Z, z, hz, hz', hZ, e m ≪≫ ψ, ?_⟩
    rw [Iso.trans_hom, Category.assoc, hψ, hφ, he]

/-! ### Determinants of the universal quotients -/

section Determinant

/-- A smooth projective morphism `x : X ⟶ S` from a quasi-compact quasi-separated scheme factors
through an open and closed subscheme of `S` that is quasi-compact and quasi-separated, namely
through its image. -/
private theorem exists_smooth_isProjective_comp_eq {S X : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X] (x : X ⟶ S) [Smooth x] [IsProjective x] :
    ∃ (U : Scheme.{u}) (_ : CompactSpace U) (_ : QuasiSeparatedSpace U) (i : U ⟶ S)
      (_ : IsOpenImmersion i) (_ : IsClosedImmersion i) (x' : X ⟶ U) (_ : Smooth x')
      (_ : IsProjective x'), x' ≫ i = x := by
  let U : S.Opens := ⟨Set.range x, x.isOpenMap.isOpen_range⟩
  have hU : Set.range U.ι = Set.range x := U.range_ι
  let x' : X ⟶ U := IsOpenImmersion.lift U.ι x hU.ge
  have hx' : x' ≫ U.ι = x := IsOpenImmersion.lift_fac _ _ _
  have : IsClosedImmersion U.ι := .of_isPreimmersion _ (hU ▸ x.isClosedMap.isClosed_range)
  -- `x'` is the base change of `x` along the monomorphism `U ⟶ S`.
  have hP : IsPullback (𝟙 X) x' x U.ι := by
    refine ⟨⟨by simp [hx']⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ s.fst) (by simp) (fun s ↦ ?_)
      (fun s m h _ ↦ by simpa using h)⟩⟩
    rw [← cancel_mono U.ι, Category.assoc, hx', s.condition]
  have : Surjective x' := ⟨fun u ↦ by
    obtain ⟨y, hy⟩ : U.ι u ∈ Set.range x := hU ▸ ⟨u, rfl⟩
    exact ⟨y, U.ι.isOpenEmbedding.injective (by rw [← hy, ← hx', Scheme.Hom.comp_apply])⟩⟩
  have h₁ : Smooth x' := MorphismProperty.of_isPullback hP ‹_›
  have h₂ : IsProjective x' := MorphismProperty.of_isPullback hP ‹_›
  exact ⟨U, x'.surjective.compactSpace x'.continuous, quasiSeparatedSpace_of_surjective x', U.ι,
    inferInstance, ‹_›, x', h₁, h₂, hx'⟩

variable {S X : Scheme.{u}} (x : X ⟶ S) [Smooth x] [IsProjective x] {hX : (p : Γ(X, ⊤)) = 0}
  (F : ℕᵒᵖ ⥤ Scheme.{u}) (E : ∀ i : ℕ, FiniteLocallyFreeSheaf (F.obj (op i))) (k : ℕ → ℕ)
  (hE : ∀ i, (p : Γ(grassmannian (E i).obj (k i), ⊤)) = 0)
  (e : ∀ i, F.obj (op (i + 1)) ≅ (grassmannian (E i).obj (k i)).perfection p (hE i))
  (he : ∀ i, (e i).hom ≫ (grassmannian (E i).obj (k i)).fromPerfection p (hE i) ≫
    grassmannianToBase (E i).obj (k i) = F.map (homOfLE i.le_succ).op)

include he

/-- **An iterated perfected Grassmannian bundle has a smooth projective model with ample weighted
determinants.** Let `S` be a scheme and let `⋯ ⟶ F 1 ⟶ F 0` be a tower of schemes such that `F 0` is
the perfection of a smooth projective `S`-scheme `X` and `F (i + 1)` is the perfection of the
Grassmannian of rank-`k i` quotients of a vector bundle `E i` on `F i`. Let `b` be an ample class on
`F 0`. Then `F m` is isomorphic over `S` to the perfection of a smooth projective `S`-scheme `Y`
with the following property. There is a constant `C` such that, for all exponents with `w m > 0` and
`C * w (i + 1) ≤ w i` for `i < m`, the product of the pullbacks to `F m` of `b ^ w 0` and of the
`w (i + 1)`-st powers of the determinants of the universal quotients of rank `k i` is the pullback
of an ample class on `Y` from some stage of the Frobenius tower. -/
theorem exists_smooth_isProjective_isAmple_det_of_tower (e₀ : F.obj (op 0) ≅ X.perfection p hX)
    {b : LineBundleClass (F.obj (op 0))} (hb : b.IsAmple) (m : ℕ) :
    ∃ (Y : Scheme.{u}) (y : Y ⟶ S) (_ : Smooth y) (_ : IsProjective y) (hY : (p : Γ(Y, ⊤)) = 0)
      (φ : F.obj (op m) ≅ Y.perfection p hY),
      φ.hom ≫ Y.fromPerfection p hY ≫ y =
        F.map (homOfLE m.zero_le).op ≫ e₀.hom ≫ X.fromPerfection p hX ≫ x ∧
      ∃ C : ℕ, ∀ w : ℕ → ℕ, 0 < w m → (∀ i < m, C * w (i + 1) ≤ w i) →
        ∃ (n : ℕ) (c : LineBundleClass Y), c.IsAmple ∧
          LineBundleClass.pullback (φ.hom ≫ Y.fromPerfectionStage p hY n) c =
            LineBundleClass.pullback (F.map (homOfLE m.zero_le).op) b ^ w 0 *
              ∏ i : Fin m, LineBundleClass.pullback (F.map (homOfLE i.is_lt).op)
                (LineBundleClass.pullback
                  ((e i).hom ≫ (grassmannian (E i).obj (k i)).fromPerfection p (hE i))
                  (.mk (grassmannianUniversalQuotient (E i).obj (k i)).det)) ^ w (i + 1) := by
  -- As `b` is ample, `X` is quasi-compact and quasi-separated. Replace `S` by the image of `X`.
  obtain ⟨-, a, ha, -⟩ := exists_isAmple_pullback_fromPerfectionStage_eq (hb.pullback e₀.inv)
  have := ha.compactSpace
  have := ha.quasiSeparatedSpace
  obtain ⟨U, _, _, i, _, _, x, _, _, rfl⟩ := exists_smooth_isProjective_comp_eq x
  let s (i : ℕ) : F.obj (op i) ⟶ U :=
    F.map (homOfLE i.zero_le).op ≫ e₀.hom ≫ X.fromPerfection p hX ≫ x
  have hs₀ : e₀.hom ≫ X.fromPerfection p hX ≫ x = s 0 := by simp [s]
  have hs (i : ℕ) : (e i).hom ≫ (grassmannian (E i).obj (k i)).fromPerfection p (hE i) ≫
      grassmannianToBase (E i).obj (k i) ≫ s i = s (i + 1) := by
    rw [reassoc_of% he, ← F.map_comp_assoc, ← op_comp, homOfLE_comp]
  obtain ⟨Y, y, hy, hy', hY, φ, hφ⟩ := exists_smooth_isProjective_perfection_iso_of_tower x
    (fun i : Fin (m + 1) ↦ F.obj (op i)) (fun i ↦ s i) e₀ hs₀ (fun i ↦ E i) (fun i ↦ k i)
    (fun i ↦ hE i) (fun i ↦ e i) (fun i ↦ hs i) (Fin.last m)
  -- The composites `F (i + 1) ≅ G(k i, E i)^perf ⟶ G(k i, E i)` are affine.
  obtain ⟨C, hC⟩ := exists_forall_isAmple_det_of_tower F (fun i ↦ (E i).obj) k
    (fun i ↦ (e i).hom ≫ (grassmannian (E i).obj (k i)).fromPerfection p (hE i))
    (fun i ↦ (Category.assoc _ _ _).trans (he i)) hb m
  refine ⟨Y, y ≫ i, inferInstance, .comp_right_of_isClosedImmersion y i, hY, φ, by
    simpa [s] using congr($hφ ≫ i), C, fun w hw hwC ↦ ?_⟩
  obtain ⟨n, c, hc, h⟩ := exists_isAmple_pullback_fromPerfectionStage_eq
    ((hC w hw hwC).pullback φ.inv)
  refine ⟨n, c, hc, ?_⟩
  rw [← LineBundleClass.pullback_comp, h, LineBundleClass.pullback_comp, Iso.hom_inv_id,
    LineBundleClass.pullback_id]

end Determinant

end AlgebraicGeometry.Scheme
