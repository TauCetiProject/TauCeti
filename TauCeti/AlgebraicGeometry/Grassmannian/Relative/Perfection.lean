/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Limit
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Smooth
public import TauCeti.AlgebraicGeometry.Morphisms.Projective.Basic
public import TauCeti.AlgebraicGeometry.Schubert.RelativeFlag.BaseChange
import TauCeti.AlgebraicGeometry.Frobenius.Perfection.VectorBundle
import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Comap.Basic
import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Projective
import TauCeti.AlgebraicGeometry.Morphisms.Projective.Composition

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

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), 8.6.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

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

end AlgebraicGeometry.Scheme
