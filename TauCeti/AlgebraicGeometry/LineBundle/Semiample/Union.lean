/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Limits.GeometricPushout
public import TauCeti.AlgebraicGeometry.LineBundle.Semiample.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Contraction.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Ample
import TauCeti.AlgebraicGeometry.Descent.Contraction.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.CanonicalSection
import TauCeti.AlgebraicGeometry.Frobenius.Factorization
import TauCeti.AlgebraicGeometry.Frobenius.Thickening
import TauCeti.AlgebraicGeometry.IdealSheaf.MayerVietoris
import TauCeti.AlgebraicGeometry.IdealSheaf.Power
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.AlgebraicGeometry.LineBundle.FrameTorsor.Frobenius
import TauCeti.AlgebraicGeometry.LineBundle.Semiample.Frobenius
import TauCeti.AlgebraicGeometry.LineBundle.Semiample.Keel
import TauCeti.AlgebraicGeometry.Morphisms.UniversalHomeomorphism
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.ToSpecZMod
import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.ZeroSection
import TauCeti.Topology.Category.TopCat.Pushout

/-!
# Gluing semiample line bundles along a union in positive characteristic

Let `X` be a scheme of characteristic `p` which is the union of two closed subschemes `V₁` and `V₂`
with intersection `T`, and let `b` be a line-bundle class on `X`. If `b` is semiample on `V₁` and on
`V₂`, it need not be semiample on `X`. Keel's gluing theorem gives a condition: let `g : V₂ ⟶ Z` be
the morphism defined by `b` on `V₂`, so that a power of `b` on `V₂` is the pullback of an ample
class `a` on a scheme `Z` proper over a Noetherian ring. If `T ⟶ Z` is proper with geometrically
connected fibres, then `b` is semiample as soon as it is semiample on `V₁`.

Here the condition on fibres is stated through a factorization `T ⟶ W ⟶ Z` of the restriction of
`g` to `T`, such as its Stein factorization: `c : T ⟶ W` is a contraction and `q : W ⟶ Z` is finite
and universally injective. The union is allowed to be any geometric pushout.

Some condition of this kind is necessary. Let `V₁` and `V₂` be two projective lines meeting in two
points, and let `b` have degree zero on both. Then `b` is trivial on `V₁` and on `V₂`, and `Z` is a
point, but `b` is semiample only if it is torsion, and `Pic⁰(X) = 𝔾ₘ`. Here `W` consists of two
points. If the lines are instead tangent at one point then `W ⟶ Z` is universally injective, but
`Pic⁰(X) = 𝔾ₐ`, which is torsion only in positive characteristic.

**The proof.** Sections of a line bundle `L` over a morphism `Y ⟶ X` are regarded as morphisms from
`Y` to the total space `𝕍(L)` over `X`. These can be glued along the pushout `X`. Suppose that `b`
is the class of `L` and that `b` on `V₂` is the pullback of the class of `A` on `Z`.

* A section `s` of `L` on `V₁` restricts to a morphism `T ⟶ 𝕍(A)` over `Z`. As `𝕍(A)` is affine
  over `Z`, this descends along the contraction `c` to a morphism `W ⟶ 𝕍(A)`. The map from `W` to
  its image in `Z` is a finite universal homeomorphism, so a power of the Frobenius of the image
  factors through it. After composing with this power we obtain a section of `A ^ p ^ N` on the
  image, which extends to `Z` for large `N` by Serre's vanishing theorem, as `Z` is proper over a
  Noetherian ring. Its pullback to `V₂` glues with `s ^ p ^ N`. This gives sections of powers of
  `b` that generate at the points of `V₁`, and also at the points of `V₂` which `g` maps into the
  image of `T`, because the glued sections are pulled back from `Z` on `V₂`.
* At the remaining points of `V₂` use a section of a power of `A` which vanishes on the image of
  `T`. It is nilpotent on the scheme `T`, so some `p ^ N`-th power of it glues with the zero section
  on `V₁`.

**Extending semiampleness over one of the two subschemes.** The same method gives a statement in
which `V₁ = V(I)` and `V₂ = V(J)` play different roles, without a morphism `g`. Suppose that `D` is
an effective Cartier divisor on `V(J)`, with support `V(I) ∩ V(J)`, such that `b ^ n (-D)` is ample
on `V(J)`. If `X` is proper over a Noetherian ring and covered by `V(I)` and `V(J)`, then `b` is
semiample as soon as it is semiample on `V(I)`. For the proof, replace `V(I)` by a thickening which
contains `D`. A high power of Frobenius maps a multiple of `D` into `D`, so sections over `V(I)`
pull back along it to this multiple, and they extend from there to `V(J)` by Serre's vanishing
theorem. The remaining points of `V(J)` are treated with sections which vanish on `D`. For
`V(J) = X` this is Keel's extension theorem from a divisor. In general it is the inductive step in
the proof of his criterion for semiampleness on reducible schemes.

## Main results

All are in the namespace `TauCeti.AlgebraicGeometry.LineBundleClass`.

* `isSemiample_iff_pullback_of_isGeometricPushout`: the gluing theorem for a geometric pushout.
* `isSemiample_pullback_subschemeι_inf_iff`: the gluing theorem for the union `V(I ⊓ J)` of two
  closed subschemes `V(I)` and `V(J)`.
* `isSemiample_pullback_subschemeι_last_iff`: the gluing theorem for a finite union, obtained by
  adding one closed subscheme at a time.
* `isSemiample_iff_pullback_subschemeι_of_isAmple_pow_mul`: semiampleness extends from `V(I)` to the
  union `X` of `V(I)` and `V(J)`, if `X` is proper over a Noetherian ring and `b ^ n (-D)` is ample
  on `V(J)` for an effective Cartier divisor `D` on `V(J)` with support `V(I) ∩ V(J)`.

For unions that are all of `X` up to nilpotents, combine these with
`isSemiample_pullback_subschemeι_iff_of_isNilpotent`.

## References

* S. Keel, *Basepoint freeness for nef and big line bundles in positive characteristic*, Ann. of
  Math. 149 (1999), 253–286, Section 2.
* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §8.4, where Keel's gluing theorem is applied to determinant line bundles.
-/

public section

open CategoryTheory Limits MonoidalCategory Filter AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace TauCeti.AlgebraicGeometry

/-! ### Gluing morphisms over a pushout

In this section `d : D ⟶ Z` and `e : E ⟶ X` play the role of the total spaces of line bundles on `Z`
and `X` whose pullbacks to `V₂` have the same total space `P`. -/

section Gluing

variable {T V₁ V₂ X Z W E D P : Scheme.{u}} {p : ℕ} [Fact p.Prime]
  {j₁ : T ⟶ V₁} {j₂ : T ⟶ V₂} {i₁ : V₁ ⟶ X} {i₂ : V₂ ⟶ X} {g : V₂ ⟶ Z}
  {e : E ⟶ X} {d : D ⟶ Z} {a : P ⟶ D} {l : P ⟶ E} {r : P ⟶ V₂}

/-- A morphism `s : V₁ ⟶ E` over a power of Frobenius and a morphism `t : Z ⟶ D` over a power of
Frobenius glue to a morphism from the pushout `X`, if `s` and `g ≫ t` agree on `T`. -/
private theorem exists_glue (hpush : IsPushout j₁ j₂ i₁ i₂) (hX : (p : Γ(X, ⊤)) = 0)
    (hZ : (p : Γ(Z, ⊤)) = 0) (hD : IsPullback a r d g) (hE : IsPullback l r e i₂) {N : ℕ}
    {s : V₁ ⟶ E} (hs : s ≫ e = V₁.iterateFrobenius p (natCast_eq_zero_of_hom i₁ hX) N ≫ i₁)
    {t : Z ⟶ D} (ht : t ≫ d = Z.iterateFrobenius p hZ N)
    (m : T ⟶ P) (hml : m ≫ l = j₁ ≫ s) (hma : m ≫ a = j₂ ≫ g ≫ t)
    (hmr : m ≫ r = j₂ ≫ V₂.iterateFrobenius p (natCast_eq_zero_of_hom i₂ hX) N) :
    ∃ v : X ⟶ E, v ≫ e = X.iterateFrobenius p hX N ∧ i₁ ≫ v = s ∧
      ∃ w : V₂ ⟶ P, w ≫ a = g ≫ t ∧ w ≫ l = i₂ ≫ v := by
  let w := hD.lift (g ≫ t) (V₂.iterateFrobenius p (natCast_eq_zero_of_hom i₂ hX) N)
    (by rw [Category.assoc, ht, iterateFrobenius_naturality])
  have hwa : w ≫ a = g ≫ t := hD.lift_fst _ _ _
  have hwr : w ≫ r = V₂.iterateFrobenius p (natCast_eq_zero_of_hom i₂ hX) N := hD.lift_snd _ _ _
  have hm : j₂ ≫ w = m := hD.hom_ext (by rw [Category.assoc, hwa, hma])
    (by rw [Category.assoc, hwr, hmr])
  have hsw : j₁ ≫ s = j₂ ≫ w ≫ l := by rw [reassoc_of% hm, hml]
  refine ⟨hpush.desc s (w ≫ l) hsw, ?_, hpush.inl_desc _ _ _, w, hwa, (hpush.inr_desc _ _ _).symm⟩
  apply hpush.hom_ext
  · rw [hpush.inl_desc_assoc, hs, iterateFrobenius_naturality]
  · rw [hpush.inr_desc_assoc, Category.assoc, hE.w, reassoc_of% hwr, iterateFrobenius_naturality]

/-- If a section `t` of `D` maps the image of `T` into the zero section, then after a power of
Frobenius it glues with the zero section on `V₁`. -/
private theorem exists_glue_zero [AlgebraicGeometry.IsNoetherian T] (hpush : IsPushout j₁ j₂ i₁ i₂)
    (hX : (p : Γ(X, ⊤)) = 0) (hZ : (p : Γ(Z, ⊤)) = 0) (hD : IsPullback a r d g)
    (hE : IsPullback l r e i₂)
    {zD : Z ⟶ D} [IsClosedImmersion zD] (hzD : zD ≫ d = 𝟙 Z) {zE : X ⟶ E} (hzE : zE ≫ e = 𝟙 X)
    {zP : V₂ ⟶ P} (hzr : zP ≫ r = 𝟙 V₂) (hza : zP ≫ a = g ≫ zD) (hzl : zP ≫ l = i₂ ≫ zE)
    (t : Z ⟶ D) (ht : t ≫ d = 𝟙 Z) (hrange : Set.range (j₂ ≫ g ≫ t) ⊆ Set.range zD) :
    ∃ (N : ℕ) (v : X ⟶ E), v ≫ e = X.iterateFrobenius p hX N ∧
      ∃ w : V₂ ⟶ P, w ≫ a = g ≫ Z.iterateFrobenius p hZ N ≫ t ∧ w ≫ l = i₂ ≫ v := by
  have h₂ := natCast_eq_zero_of_hom i₂ hX
  have hT := natCast_eq_zero_of_hom j₂ h₂
  obtain ⟨N, y, hy⟩ := Scheme.Hom.exists_comp_eq_iterateFrobenius_comp hT zD _ hrange
  have hy' : y = T.iterateFrobenius p hT N ≫ j₂ ≫ g := by
    simpa [hzD, ht] using congr($hy ≫ d)
  obtain ⟨v, hv, -, w, hwa, hwl⟩ := exists_glue hpush hX hZ hD hE (N := N)
    (s := V₁.iterateFrobenius p (natCast_eq_zero_of_hom i₁ hX) N ≫ i₁ ≫ zE)
    (t := Z.iterateFrobenius p hZ N ≫ t) (by simp [hzE]) (by simp [ht])
    (T.iterateFrobenius p hT N ≫ j₂ ≫ zP)
    (by rw [Category.assoc, Category.assoc, hzl, ← hpush.w_assoc,
      iterateFrobenius_naturality_assoc])
    (by
      simp only [Category.assoc, hza]
      rw [← iterateFrobenius_naturality_assoc h₂ hZ g, ← iterateFrobenius_naturality_assoc hT h₂ j₂,
        ← hy, hy']
      simp only [Category.assoc])
    (by simp only [Category.assoc, hzr, Category.comp_id, iterateFrobenius_naturality hT h₂])
  exact ⟨N, v, hv, w, hwa, hwl⟩

/-- If `T ⟶ Z` is a contraction `c` followed by a finite universally injective morphism `q`, and
sections of `D` over the image of `q` extend to `Z` after high powers of Frobenius, then after a
fixed power of Frobenius every section `s` of `E` over `V₁` extends to `X`, by a morphism which on
`V₂` comes from `Z`. -/
private theorem exists_glue_of_contraction [AlgebraicGeometry.IsNoetherian Z]
    (hpush : IsPushout j₁ j₂ i₁ i₂) (hX : (p : Γ(X, ⊤)) = 0)
    (hZ : (p : Γ(Z, ⊤)) = 0) (hD : IsPullback a r d g) (hE : IsPullback l r e i₂)
    [IsAffineHom d] {c : T ⟶ W} {q : W ⟶ Z} [IsContraction c] [IsFinite q] [UniversallyInjective q]
    (hcq : c ≫ q = j₂ ≫ g)
    (hlift : ∀ᶠ N : ℕ in atTop, ∀ t : q.image ⟶ D, t ≫ d = q.imageι ≫ Z.iterateFrobenius p hZ N →
      ∃ t' : Z ⟶ D, t' ≫ d = Z.iterateFrobenius p hZ N ∧ q.imageι ≫ t' = t) :
    ∃ N : ℕ, ∀ s : V₁ ⟶ E, s ≫ e = i₁ → ∃ v : X ⟶ E, v ≫ e = X.iterateFrobenius p hX N ∧
      i₁ ≫ v = V₁.iterateFrobenius p (natCast_eq_zero_of_hom i₁ hX) N ≫ s ∧
      ∃ (t : Z ⟶ D) (w : V₂ ⟶ P), w ≫ a = g ≫ t ∧ w ≫ l = i₂ ≫ v := by
  have h₂ := natCast_eq_zero_of_hom i₂ hX
  have hT := natCast_eq_zero_of_hom j₂ h₂
  have h₁ := natCast_eq_zero_of_hom i₁ hX
  have hW := natCast_eq_zero_of_hom q hZ
  have hI := natCast_eq_zero_of_hom q.imageι hZ
  have : AlgebraicGeometry.IsNoetherian q.image := isNoetherian_of_finiteType q.imageι
  have : IsFinite (q.toImage ≫ q.imageι) := by rwa [q.toImage_imageι]
  have : IsFinite q.toImage := .of_comp q.toImage q.imageι
  have : UniversallyInjective (q.toImage ≫ q.imageι) := by rwa [q.toImage_imageι]
  have : IsUniversalHomeomorphism q.toImage :=
    (isUniversalHomeomorphism_iff_isIntegralHom_universallyInjective_surjective _).mpr
      ⟨inferInstance, .of_comp q.toImage q.imageι, .of_universallyClosed_of_isDominant q.toImage⟩
  obtain ⟨k, y, hqy, hyq⟩ := q.toImage.exists_comp_eq_iterateFrobenius hI
  obtain ⟨n, hn⟩ := eventually_atTop.mp hlift
  refine ⟨n + k, fun s hs ↦ ?_⟩
  let m := hE.lift (j₁ ≫ s) j₂ (by rw [Category.assoc, hs, hpush.w])
  have hml : m ≫ l = j₁ ≫ s := hE.lift_fst _ _ _
  have hmr : m ≫ r = j₂ := hE.lift_snd _ _ _
  obtain ⟨s', ⟨hs'd, hs'⟩, -⟩ := c.existsUnique_comp_eq_of_isAffineHom q
    (fun _ ↦ IsContraction.isIso_app _) d (m ≫ a)
    (by rw [Category.assoc, hD.w, reassoc_of% hmr, hcq])
  obtain ⟨t, htd, ht⟩ := hn (n + k) (Nat.le_add_right n k)
    (q.image.iterateFrobenius p hI n ≫ y ≫ s') (by
      have : y ≫ q = q.image.iterateFrobenius p hI k ≫ q.imageι := by
        rw [← hyq, Category.assoc, Scheme.Hom.toImage_imageι]
      rw [Category.assoc, Category.assoc, hs'd, this, ← iterateFrobenius_naturality hI hZ,
        Scheme.iterateFrobenius_add, Category.assoc])
  obtain ⟨v, hv, hsv, w, hwa, hwl⟩ := exists_glue hpush hX hZ hD hE (N := n + k)
    (s := V₁.iterateFrobenius p h₁ (n + k) ≫ s) (by rw [Category.assoc, hs]) htd
    (T.iterateFrobenius p hT (n + k) ≫ m)
    (by rw [Category.assoc, hml, iterateFrobenius_naturality_assoc])
    (by
      rw [← reassoc_of% hcq, ← q.toImage_imageι_assoc, ht,
        ← iterateFrobenius_naturality_assoc hW hI, reassoc_of% hqy, Category.assoc, ← hs',
        iterateFrobenius_naturality_assoc hT hW, Scheme.iterateFrobenius_add, Category.assoc])
    (by rw [Category.assoc, hmr, iterateFrobenius_naturality])
  exact ⟨v, hv, hsv, t, w, hwa, hwl⟩

/-- Let `w : V₂ ⟶ P` compare a morphism `v : X ⟶ E` with a morphism `t : Z ⟶ D`, where the zero
section of `P` is the preimage of those of `D` and `E`. Then `v` maps the image of `y : V₂` into the
zero section exactly when `t` maps the image of `y` in `Z` into the zero section. -/
private theorem apply_mem_range_iff_of_comp_eq {zD : Z ⟶ D} {zE : X ⟶ E} {zP : V₂ ⟶ P}
    (haz : ∀ y, a y ∈ Set.range zD ↔ y ∈ Set.range zP)
    (hlz : ∀ y, l y ∈ Set.range zE ↔ y ∈ Set.range zP) {v : X ⟶ E} {t : Z ⟶ D} {w : V₂ ⟶ P}
    (hwa : w ≫ a = g ≫ t) (hwl : w ≫ l = i₂ ≫ v) (y : V₂) :
    v (i₂ y) ∈ Set.range zE ↔ t (g y) ∈ Set.range zD := by
  rw [← Scheme.Hom.comp_apply, ← hwl, Scheme.Hom.comp_apply, hlz, ← haz, ← Scheme.Hom.comp_apply,
    hwa, Scheme.Hom.comp_apply]

end Gluing

namespace LineBundleClass

/-! ### Sections of powers at the points of a pushout -/

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {p : ℕ} [Fact p.Prime]

/-- **Serre vanishing and Frobenius.** For an ample line bundle `A` on `Z` and `N` large, sections
of `A` over the restriction of the `N`-th power of Frobenius to `V(I)` extend to `Z`. -/
private theorem eventually_exists_comp_totalSpaceProj_eq_and_subschemeι_comp_eq {Z : Scheme.{u}}
    (f : Z ⟶ Spec (.of R)) [IsProper f] (hZ : (p : Γ(Z, ⊤)) = 0) {A : InvertibleSheaf Z}
    (hA : (mk A).IsAmple) (I : Z.IdealSheafData) :
    ∀ᶠ N : ℕ in atTop, ∀ t : I.subscheme ⟶
        ((totalSpaceScheme Z).obj ((InvertibleSheaf.toFiniteLocallyFree Z).obj A)).left,
      t ≫ totalSpaceProj _ = I.subschemeι ≫ Z.iterateFrobenius p hZ N →
        ∃ t', t' ≫ totalSpaceProj _ = Z.iterateFrobenius p hZ N ∧ I.subschemeι ≫ t' = t := by
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian f
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (Fact.out : p.Prime).one_lt).eventually
    (A.eventually_subsingleton_cohomology_tensor_tensorPow_of_isAmple hA f I.sheaf)] with N hN t ht
  obtain ⟨e⟩ := (mk_eq_pullback_mk_iff (Z.iterateFrobenius p hZ N)
    (K := A.objTensorPow (p ^ N)) (L := A)).mp (by rw [mk_objTensorPow, pullback_iterateFrobenius])
  exact exists_comp_totalSpaceProj_eq_and_subschemeι_comp_eq _ e I
    ((Scheme.Modules.subsingleton_cohomology_congr (β_ I.sheaf _) 1).mp (hN 1 one_pos)) ht

variable {T V₁ V₂ X Z W : Scheme.{u}} {j₁ : T ⟶ V₁} {j₂ : T ⟶ V₂} {i₁ : V₁ ⟶ X} {i₂ : V₂ ⟶ X}
  {g : V₂ ⟶ Z} {c : T ⟶ W} {q : W ⟶ Z}

/-- A morphism `v : X ⟶ 𝕍(L)` over the `N`-th power of Frobenius gives a section of `L ^ p ^ N`
which vanishes exactly at the points mapped into the zero section. -/
private theorem exists_section_of_comp_eq (hX : (p : Γ(X, ⊤)) = 0) {L : InvertibleSheaf X} {N : ℕ}
    {v : X ⟶ ((totalSpaceScheme X).obj ((InvertibleSheaf.toFiniteLocallyFree X).obj L)).left}
    (hv : v ≫ totalSpaceProj _ = X.iterateFrobenius p hX N) :
    ∃ s : Γ((L.objTensorPow (p ^ N)).obj, ⊤), ∀ x, v x ∈ Set.range (totalSpaceZeroSection _) ↔
      x ∉ (L.objTensorPow (p ^ N)).obj.nonvanishingLocus s :=
  exists_section_of_totalSpace_lift _ (by rw [mk_objTensorPow, pullback_iterateFrobenius]) hv

/-- Some power `L ^ p ^ N` has, at each point of `V₁`, a nonvanishing section on `X`, whose
vanishing at a point of `V₂` depends only on the image of the point in `Z`. -/
private theorem exists_section_of_mem_range [IsContraction c] [IsFinite q] [UniversallyInjective q]
    (hpush : IsPushout j₁ j₂ i₁ i₂) (hX : (p : Γ(X, ⊤)) = 0) (f : Z ⟶ Spec (.of R)) [IsProper f]
    (hZ : (p : Γ(Z, ⊤)) = 0) (hcq : c ≫ q = j₂ ≫ g) {L : InvertibleSheaf X}
    (hL : (pullback i₁ (mk L)).IsGloballyGenerated) {A : InvertibleSheaf Z} (hA : (mk A).IsAmple)
    (hLA : pullback i₂ (mk L) = pullback g (mk A)) :
    ∃ N : ℕ, ∀ y : V₁, ∃ s : Γ((L.objTensorPow (p ^ N)).obj, ⊤),
      i₁ y ∈ (L.objTensorPow (p ^ N)).obj.nonvanishingLocus s ∧
        ∀ z z', g z = g z' → i₂ z ∈ (L.objTensorPow (p ^ N)).obj.nonvanishingLocus s →
          i₂ z' ∈ (L.objTensorPow (p ^ N)).obj.nonvanishingLocus s := by
  have : AlgebraicGeometry.IsNoetherian Z := isNoetherian_of_finiteType f
  rw [pullback_mk, isGloballyGenerated_mk_iff] at hL
  obtain ⟨a, ha, -, har⟩ := exists_isPullback_totalSpaceProj_of_mk_eq g _ A (pullback_mk g A).symm
  obtain ⟨l, hl, -, hlr⟩ := exists_isPullback_totalSpaceProj_of_mk_eq i₂
    ((InvertibleSheaf.pullback g).obj A) L (by rw [hLA, pullback_mk])
  obtain ⟨N, hN⟩ := exists_glue_of_contraction hpush hX hZ ha hl hcq
    (eventually_exists_comp_totalSpaceProj_eq_and_subschemeι_comp_eq f hZ hA _)
  refine ⟨N, fun y ↦ ?_⟩
  obtain ⟨s₀, hs₀⟩ := InvertibleSheaf.isGloballyGenerated_iff.mp hL y
  obtain ⟨s, hs, hsy⟩ := exists_totalSpace_lift_of_section i₁ (pullback_mk i₁ L).symm s₀
  obtain ⟨v, hv, hsv, t, w, hwa, hwl⟩ := hN s hs
  obtain ⟨σ, hσ⟩ := exists_section_of_comp_eq hX hv
  have key (z : V₂) : i₂ z ∉ (L.objTensorPow (p ^ N)).obj.nonvanishingLocus σ ↔
      t (g z) ∈ Set.range (totalSpaceZeroSection _) :=
    (hσ _).symm.trans (apply_mem_range_iff_of_comp_eq har hlr hwa hwl z)
  refine ⟨σ, ?_, fun z z' h ↦ ?_⟩
  · refine not_not.mp ((hσ _).not.mp ?_)
    rw [← Scheme.Hom.comp_apply, hsv, Scheme.Hom.comp_apply, iterateFrobenius_apply, hsy]
    exact not_not.mpr hs₀
  · rw [← not_imp_not, key, key, h]
    exact id

/-- Let `t` be a section of a positive power of `A` on `Z` which vanishes at the points of the image
of `T`. After a power of Frobenius its pullback to `V₂` extends by zero, so that a positive power of
`L` has a section on `X` which vanishes at no point of `V₂` at which `t` does not vanish. -/
private theorem exists_section_of_forall_notMem [AlgebraicGeometry.IsNoetherian T]
    (hpush : IsPushout j₁ j₂ i₁ i₂) (hX : (p : Γ(X, ⊤)) = 0) (hZ : (p : Γ(Z, ⊤)) = 0)
    {L : InvertibleSheaf X} {A B : InvertibleSheaf Z}
    (hLA : pullback i₂ (mk L) = pullback g (mk A)) {m : ℕ} (hm : 0 < m) (hB : mk B = mk A ^ m)
    (s : Γ(B.obj, ⊤)) (hs : ∀ x, g (j₂ x) ∉ B.obj.nonvanishingLocus s) :
    ∃ n : ℕ, 0 < n ∧ ∃ (M : InvertibleSheaf X) (_ : mk M = mk L ^ n) (s' : Γ(M.obj, ⊤)),
      ∀ y : V₂, g y ∈ B.obj.nonvanishingLocus s → i₂ y ∈ M.obj.nonvanishingLocus s' := by
  obtain ⟨t, ht, hts⟩ := exists_totalSpace_lift_of_section (𝟙 Z) (L := B) (K := B)
    (pullback_id _).symm s
  obtain ⟨a, ha, haz, har⟩ :=
    exists_isPullback_totalSpaceProj_of_mk_eq g _ B (pullback_mk g B).symm
  obtain ⟨l, hl, hlz, hlr⟩ := exists_isPullback_totalSpaceProj_of_mk_eq i₂
    ((InvertibleSheaf.pullback g).obj B) (L.objTensorPow m)
    (by rw [mk_objTensorPow, pullback_pow, hLA, ← pullback_pow, ← hB, pullback_mk])
  obtain ⟨N, v, hv, w, hwa, hwl⟩ := exists_glue_zero hpush hX hZ ha hl
    (totalSpaceZeroSection_comp_totalSpaceProj _) (totalSpaceZeroSection_comp_totalSpaceProj _)
    (totalSpaceZeroSection_comp_totalSpaceProj _) haz hlz t ht (by
      rintro _ ⟨x, rfl⟩
      rw [← Category.assoc, Scheme.Hom.comp_apply, hts, Scheme.Hom.comp_apply]
      exact hs x)
  obtain ⟨σ, hσ⟩ := exists_section_of_comp_eq hX hv
  refine ⟨m * p ^ N, Nat.mul_pos hm (Nat.pow_pos (Fact.out : p.Prime).pos), _,
    by rw [mk_objTensorPow, mk_objTensorPow, pow_mul], σ, fun y hy ↦ not_not.mp ((hσ _).not.mp ?_)⟩
  rw [apply_mem_range_iff_of_comp_eq har hlr hwa hwl, Scheme.Hom.comp_apply,
    iterateFrobenius_apply, hts]
  exact not_not.mpr hy

/-- Let `C ⊆ Z` be a closed set containing the image of `T`. Every point outside `C` has a
neighbourhood `U` such that a fixed positive power of `L` has a section on `X` which vanishes at no
point of `V₂` over `U`. -/
private theorem exists_section_of_notMem_range [AlgebraicGeometry.IsNoetherian T]
    (hpush : IsPushout j₁ j₂ i₁ i₂) (hX : (p : Γ(X, ⊤)) = 0) (hZ : (p : Γ(Z, ⊤)) = 0)
    {L : InvertibleSheaf X} {A : InvertibleSheaf Z} (hA : (mk A).IsAmple)
    (hLA : pullback i₂ (mk L) = pullback g (mk A)) {C : Set Z} (hC : IsClosed C)
    (hjC : Set.range (j₂ ≫ g) ⊆ C) {z : Z} (hz : z ∉ C) :
    ∃ n : ℕ, 0 < n ∧ ∃ U : Z.Opens, z ∈ U ∧ ∃ (M : InvertibleSheaf X) (_ : mk M = mk L ^ n)
      (s : Γ(M.obj, ⊤)), ∀ y : V₂, g y ∈ U → i₂ y ∈ M.obj.nonvanishingLocus s := by
  obtain ⟨m, hm, B, hB, s, hzs, hsC, -⟩ :=
    hA.exists_isAffineOpen_nonvanishingLocus_le (U := ⟨Cᶜ, hC.isOpen_compl⟩) hz
  obtain ⟨n, hn, h⟩ := exists_section_of_forall_notMem hpush hX hZ hLA hm hB s
    fun x hx ↦ hsC hx (hjC ⟨x, Scheme.Hom.comp_apply _ _ _⟩)
  exact ⟨n, hn, _, hzs, h⟩

/-! ### Extending semiampleness over a closed subscheme -/

/-- Let `D` be an effective Cartier divisor on `V₂` with the same support as `T` and contained in
`T`, such that the twist of `L` by `-D` is ample on `V₂`. If `L` is globally generated on `V₁`, then
some power of `L` has, at each point of `V₁`, a nonvanishing section on `X`. -/
private theorem exists_section_of_isAmple_mul (hpush : IsPushout j₁ j₂ i₁ i₂)
    (hX : (p : Γ(X, ⊤)) = 0) (f : V₂ ⟶ Spec (.of R)) [IsProper f] [IsClosedImmersion j₂]
    {D : V₂.IdealSheafData} (hD : D.IsEffectiveCartier) {ρ : D.subscheme ⟶ T}
    (hρ : ρ ≫ j₂ = D.subschemeι) (hT : Set.range j₂ ⊆ D.support) {L : InvertibleSheaf X}
    (hL : (pullback i₁ (mk L)).IsGloballyGenerated)
    (hLD : (pullback i₂ (mk L) * mk hD.toInvertibleSheaf).IsAmple) :
    ∃ N : ℕ, ∀ y : V₁, ∃ s : Γ((L.objTensorPow (p ^ N)).obj, ⊤),
      i₁ y ∈ (L.objTensorPow (p ^ N)).obj.nonvanishingLocus s := by
  have : AlgebraicGeometry.IsNoetherian V₂ := isNoetherian_of_finiteType f
  have h₂ := natCast_eq_zero_of_hom i₂ hX
  have hT₀ := natCast_eq_zero_of_hom j₂ h₂
  have h₁ := natCast_eq_zero_of_hom i₁ hX
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  -- `T` is contained in a multiple `m D`, and for large `N` sections of `L ^ p ^ N` over `p ^ N D`
  -- extend to `V₂`.
  obtain ⟨m, hm⟩ := IdealSheafData.exists_pow_le_of_support_le (I := j₂.ker) (J := D)
    (fun U ↦ (IsLocallyNoetherian.component_noetherian U).noetherian (D.ideal U)) (by
      rw [← SetLike.coe_subset_coe, Scheme.Hom.support_ker]
      exact closure_minimal hT D.support.isClosed)
  obtain ⟨N, hN, hmN⟩ := (((tendsto_pow_atTop_atTop_of_one_lt hp).eventually
    (hLD.eventually_subsingleton_cohomology_tensor_pow_sheaf f hD)).and
    (eventually_ge_atTop m)).exists
  replace hm : D ^ p ^ N ≤ j₂.ker :=
    (IdealSheafData.pow_le_pow_right D (hmN.trans (Nat.lt_pow_self hp).le)).trans hm
  refine ⟨N, fun y ↦ ?_⟩
  rw [pullback_mk, isGloballyGenerated_mk_iff] at hL
  obtain ⟨s₀, hs₀⟩ := InvertibleSheaf.isGloballyGenerated_iff.mp hL y
  obtain ⟨t, ht, hty⟩ := exists_totalSpace_lift_of_section i₁ (pullback_mk i₁ L).symm s₀
  -- The `N`-th power of Frobenius maps `p ^ N D` to `D`, hence to `T`.
  let φ : (D ^ p ^ N).subscheme ⟶ D.subscheme := IdealSheafData.subschemeMap _ _
    (V₂.iterateFrobenius p h₂ N)
    (IdealSheafData.le_map_iff_comap_le.mpr (D.comap_iterateFrobenius_le_pow h₂ N))
  have hφ : φ ≫ D.subschemeι = (D ^ p ^ N).subschemeι ≫ V₂.iterateFrobenius p h₂ N :=
    IdealSheafData.subschemeMap_subschemeι ..
  let τ : T ⟶ (D ^ p ^ N).subscheme := IsClosedImmersion.lift (D ^ p ^ N).subschemeι j₂
    (by rwa [IdealSheafData.ker_subschemeι])
  have hτ : τ ≫ (D ^ p ^ N).subschemeι = j₂ := IsClosedImmersion.lift_fac _ _ _
  have hF : τ ≫ φ ≫ ρ = T.iterateFrobenius p hT₀ N := by
    rw [← cancel_mono j₂, Category.assoc, Category.assoc, hρ, hφ, reassoc_of% hτ,
      iterateFrobenius_naturality]
  obtain ⟨K, hK⟩ := mk_surjective (pullback i₂ (mk L) ^ p ^ N)
  obtain ⟨e⟩ := (mk_eq_pullback_mk_iff (V₂.iterateFrobenius p h₂ N ≫ i₂) (K := K) (L := L)).mp
    (by rw [hK, ← pullback_comp, pullback_iterateFrobenius])
  obtain ⟨v, hv, hDv⟩ := exists_comp_totalSpaceProj_eq_and_subschemeι_comp_eq
    (V₂.iterateFrobenius p h₂ N ≫ i₂) e (D ^ p ^ N) (hN K hK 1 one_pos) (t := φ ≫ ρ ≫ j₁ ≫ t) (by
      simp only [Category.assoc, ht]
      rw [hpush.w, reassoc_of% hρ, reassoc_of% hφ])
  -- So the pullback of `t` along Frobenius extends to `X`.
  have hw : j₁ ≫ V₁.iterateFrobenius p h₁ N ≫ t = j₂ ≫ v := by
    rw [← hτ, Category.assoc, hDv, reassoc_of% hF, iterateFrobenius_naturality_assoc hT₀ h₁]
  obtain ⟨σ, hσ⟩ := exists_section_of_comp_eq hX (v := hpush.desc _ v hw) (by
    apply hpush.hom_ext
    · rw [hpush.inl_desc_assoc, Category.assoc, ht, iterateFrobenius_naturality]
    · rw [hpush.inr_desc_assoc, hv, iterateFrobenius_naturality])
  refine ⟨σ, not_not.mp ((hσ _).not.mp ?_)⟩
  rw [← Scheme.Hom.comp_apply, hpush.inl_desc, Scheme.Hom.comp_apply, iterateFrobenius_apply, hty]
  exact not_not.mpr hs₀

/-- In the situation of `exists_section_of_isAmple_mul`, the line bundle `L` is semiample. -/
private theorem isSemiample_mk_of_isAmple_mul [CompactSpace X]
    (hpush : IsGeometricPushout j₁ j₂ i₁ i₂) (hX : (p : Γ(X, ⊤)) = 0) (f : V₂ ⟶ Spec (.of R))
    [IsProper f] [IsClosedImmersion j₂] {D : V₂.IdealSheafData} (hD : D.IsEffectiveCartier)
    {ρ : D.subscheme ⟶ T} (hρ : ρ ≫ j₂ = D.subschemeι) (hT : Set.range j₂ ⊆ D.support)
    {L : InvertibleSheaf X} (hL : (pullback i₁ (mk L)).IsGloballyGenerated)
    (hLD : (pullback i₂ (mk L) * mk hD.toInvertibleSheaf).IsAmple) : (mk L).IsSemiample := by
  have : AlgebraicGeometry.IsNoetherian T := isNoetherian_of_finiteType (j₂ ≫ f)
  obtain ⟨N, hN⟩ := exists_section_of_isAmple_mul hpush.isPushout hX f hD hρ hT hL hLD
  have h₁ (y : V₁) : ∃ n : ℕ, 0 < n ∧ ∃ (M : InvertibleSheaf X) (_ : mk M = mk L ^ n)
      (s : Γ(M.obj, ⊤)), i₁ y ∈ M.obj.nonvanishingLocus s :=
    ⟨p ^ N, Nat.pow_pos (Fact.out : p.Prime).pos, _, mk_objTensorPow _ _, hN y⟩
  refine isSemiample_iff_forall_exists_nonvanishingLocus.mpr fun x ↦ ?_
  obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ :=
    (TopCat.range_union_range_of_isPushout hpush.isPushout_base).ge (Set.mem_univ x)
  · exact h₁ y
  by_cases hy : y ∈ D.support
  · -- The points of the divisor lie on `V₁`.
    rw [← SetLike.mem_coe, ← IdealSheafData.range_subschemeι, ← hρ] at hy
    obtain ⟨z, rfl⟩ := hy
    rw [Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply j₂, ← hpush.w, Scheme.Hom.comp_apply]
    exact h₁ _
  -- At the other points take a section of a power of the ample class `L(-D)`, multiplied by the
  -- canonical section of a multiple of `D`.
  obtain ⟨m, hm, A, hA, s, hys, -⟩ := hLD.exists_isAffineOpen_nonvanishingLocus y
  obtain ⟨B, hB⟩ := mk_surjective (pullback i₂ (mk L) ^ m)
  obtain ⟨s', hs'⟩ := hD.exists_nonvanishingLocus_eq_inf_support_compl (L := A) (M := B) hm
    (by rw [hA, hB, ← mul_pow, mul_inv_cancel_right]) s
  obtain ⟨n, hn, M, hM, σ, hσ⟩ := exists_section_of_forall_notMem (g := 𝟙 V₂) hpush.isPushout hX
    (natCast_eq_zero_of_hom i₂ hX) (A := (InvertibleSheaf.pullback i₂).obj L)
    (by rw [pullback_id, pullback_mk]) hm (by rw [hB, pullback_mk]) s'
    fun x hx ↦ by
      simp only [Scheme.Hom.id_base, TopCat.hom_id, ContinuousMap.id_apply] at hx
      exact (hs' ▸ hx).2 (hT ⟨x, rfl⟩)
  refine ⟨n, hn, M, hM, σ, hσ y ?_⟩
  simp only [Scheme.Hom.id_base, TopCat.hom_id, ContinuousMap.id_apply]
  exact hs' ▸ ⟨hys, hy⟩

/-- The case of the extension theorem in which the divisor `D` on `V(J)` is contained in `V(I)`, and
`X` is replaced by the union `V(I ⊓ J)`. -/
private theorem isSemiample_pullback_inf_of_isAmple_pow_mul (hX : (p : Γ(X, ⊤)) = 0)
    (f : X ⟶ Spec (.of R)) [IsProper f] {I J : X.IdealSheafData}
    {D : J.subscheme.IdealSheafData} (hD : D.IsEffectiveCartier) (hID : I.comap J.subschemeι ≤ D)
    (hsupp : J.subschemeι ⁻¹' I.support ⊆ D.support) {b : LineBundleClass X} {n : ℕ}
    (h : (pullback J.subschemeι b ^ n * mk hD.toInvertibleSheaf).IsAmple)
    (hI : (pullback I.subschemeι b).IsSemiample) (hJ : (pullback J.subschemeι b).IsSemiample) :
    (pullback (I ⊓ J).subschemeι b).IsSemiample := by
  have : AlgebraicGeometry.IsNoetherian (I ⊓ J).subscheme :=
    isNoetherian_of_finiteType ((I ⊓ J).subschemeι ≫ f)
  -- Pass to a power `L` of `b` which is globally generated on `V(I)` with `L(-D)` ample on `V(J)`.
  obtain ⟨e, he, hbe⟩ := isSemiample_iff.mp hI
  obtain ⟨L, hL⟩ := mk_surjective (pullback (I ⊓ J).subschemeι b ^ (e * (n + 1)))
  have hLI : (pullback (IdealSheafData.inclusion inf_le_left) (mk L)).IsGloballyGenerated := by
    rw [hL, pullback_pow, pullback_comp, IdealSheafData.inclusion_subschemeι, pow_mul]
    exact hbe.pow _
  have hLJ : (pullback (IdealSheafData.inclusion inf_le_right) (mk L) *
      mk hD.toInvertibleSheaf).IsAmple := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show n ≤ e * (n + 1) by nlinarith)
    rw [hL, pullback_pow, pullback_comp, IdealSheafData.inclusion_subschemeι, hk, pow_add,
      mul_right_comm]
    exact h.mul_of_isSemiample (hJ.pow k)
  refine .of_pow (Nat.mul_pos he n.succ_pos) (hL ▸ ?_)
  obtain ⟨ρ, hρ, -⟩ := (IdealSheafData.existsUnique_lift_iff_le_ker (I ⊔ J)
    (D.subschemeι ≫ J.subschemeι)).mpr (sup_le
      (by
        rw [Scheme.Hom.ker_comp, IdealSheafData.ker_subschemeι]
        exact IdealSheafData.le_map_iff_comap_le.mpr hID)
      ((IdealSheafData.ker_subschemeι J).ge.trans (Scheme.Hom.le_ker_comp _ _)))
  refine isSemiample_mk_of_isAmple_mul (IdealSheafData.isGeometricPushout_inclusion I J)
    (natCast_eq_zero_of_hom (I ⊓ J).subschemeι hX) (J.subschemeι ≫ f) hD (ρ := ρ) ?_ ?_ hLI hLJ
  · rw [← cancel_mono J.subschemeι, Category.assoc, IdealSheafData.inclusion_subschemeι, hρ]
  · rintro _ ⟨x, rfl⟩
    refine hsupp ?_
    rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, IdealSheafData.inclusion_subschemeι]
    exact IdealSheafData.support_antitone (le_sup_left : I ≤ I ⊔ J)
      ((I ⊔ J).range_subschemeι.le ⟨x, rfl⟩)

/-- **Extending semiampleness over a closed subscheme.** Let `X` be proper over a Noetherian ring,
of characteristic `p`, and let `V(I)` and `V(J)` be closed subschemes covering `X`. Suppose that `D`
is an effective Cartier divisor on `V(J)` with support `V(I) ∩ V(J)` such that `b ^ n (-D)` is ample
on `V(J)` for some `n`. Then `b` is semiample exactly when its restriction to `V(I)` is.

For `V(J) = X` this is `isSemiample_iff_of_isAmple_pow_mul`. -/
theorem isSemiample_iff_pullback_subschemeι_of_isAmple_pow_mul (hX : (p : Γ(X, ⊤)) = 0)
    (f : X ⟶ Spec (.of R)) [IsProper f] {I J : X.IdealSheafData} (hIJ : I.support ⊔ J.support = ⊤)
    {D : J.subscheme.IdealSheafData} (hD : D.IsEffectiveCartier)
    (hID : J.subschemeι ⁻¹' I.support = D.support) {b : LineBundleClass X} {n : ℕ}
    (h : (pullback J.subschemeι b ^ n * mk hD.toInvertibleSheaf).IsAmple) :
    b.IsSemiample ↔ (pullback I.subschemeι b).IsSemiample := by
  refine ⟨fun hb ↦ hb.pullback _, fun hb ↦ ?_⟩
  have : AlgebraicGeometry.IsNoetherian X := isNoetherian_of_finiteType f
  have : AlgebraicGeometry.IsNoetherian J.subscheme :=
    isNoetherian_of_finiteType (J.subschemeι ≫ f)
  have hJ := natCast_eq_zero_of_hom J.subschemeι hX
  have hsupp : (I.comap J.subschemeι).support = D.support := by
    ext x
    simp [IdealSheafData.support_comap, ← hID]
  -- `b` is semiample on `V(J)`, because it is on the divisor.
  have hbJ : (pullback J.subschemeι b).IsSemiample := by
    rw [isSemiample_iff_of_isAmple_pow_mul hJ (J.subschemeι ≫ f) hD h hsupp.ge, pullback_comp,
      ← IdealSheafData.subschemeMap_subschemeι _ I J.subschemeι (I.le_map_comap _),
      ← pullback_comp]
    exact hb.pullback _
  -- Replace `V(I)` by a thickening containing the divisor.
  obtain ⟨m, hm⟩ := IdealSheafData.exists_pow_le_of_support_le
    (fun U ↦ (IsLocallyNoetherian.component_noetherian U).noetherian
      ((I.comap J.subschemeι).ideal U)) hsupp.ge
  have hI : (I ^ (m + 1)).support = I.support := I.support_pow_succ m
  refine (isSemiample_pullback_subschemeι_iff_of_isNilpotent hX
    ((I ^ (m + 1) ⊓ J).isNilpotent_of_support_eq_top ?_)).mp
    (isSemiample_pullback_inf_of_isAmple_pow_mul hX f hD ?_ ?_ h
      (hb.pullback_subschemeι_of_pow_le hX le_rfl) hbJ)
  · rw [IdealSheafData.support_inf, hI, hIJ]
  · rw [IdealSheafData.comap_pow]
    exact (IdealSheafData.pow_le_pow_right _ m.le_succ).trans hm
  · rw [hI, hID]

/-! ### The gluing theorem -/

/-- The gluing theorem when `p` vanishes on `Z`. -/
private theorem isSemiample_of_isGeometricPushout [IsContraction c] [IsFinite q]
    [UniversallyInjective q] (hpush : IsGeometricPushout j₁ j₂ i₁ i₂)
    (hX : (p : Γ(X, ⊤)) = 0) (f : Z ⟶ Spec (.of R)) [IsProper f] (hZ : (p : Γ(Z, ⊤)) = 0)
    (hcq : c ≫ q = j₂ ≫ g) {b : LineBundleClass X} {a : LineBundleClass Z} (ha : a.IsAmple) {n : ℕ}
    (hn : 0 < n) (hba : pullback i₂ b ^ n = pullback g a) (hb : (pullback i₁ b).IsSemiample) :
    b.IsSemiample := by
  have : AlgebraicGeometry.IsNoetherian Z := isNoetherian_of_finiteType f
  have : AlgebraicGeometry.IsNoetherian T := isNoetherian_of_finiteType (c ≫ q)
  obtain ⟨m, hm, hbm⟩ := isSemiample_iff.mp (hb.pow n)
  -- Pass to powers `L` of `b` and `A` of `a` with `L` globally generated on `V₁` and `L = g^* A`
  -- on `V₂`.
  obtain ⟨L, hL⟩ := mk_surjective (b ^ (n * m))
  obtain ⟨A, hA⟩ := mk_surjective (a ^ m)
  have hLA : pullback i₂ (mk L) = pullback g (mk A) := by
    rw [hL, hA, pullback_pow, pow_mul, hba, pullback_pow]
  replace hbm : (pullback i₁ (mk L)).IsGloballyGenerated := by
    rwa [hL, pullback_pow, pow_mul]
  replace ha : (mk A).IsAmple := hA ▸ ha.pow hm
  refine .of_pow (Nat.mul_pos hn hm) (hL ▸ ?_)
  rw [isSemiample_iff_exists_finset_forall_exists_nonvanishingLocus]
  obtain ⟨N, hN⟩ := exists_section_of_mem_range hpush.isPushout hX f hZ hcq hbm ha hLA
  -- Finitely many exponents suffice at the points of `V₂` outside the preimage of `range q`.
  have hq : IsClosed (Set.range q) := q.isClosedMap.isClosed_range
  have hjq : Set.range (j₂ ≫ g) ⊆ Set.range q := hcq ▸ Scheme.Hom.range_comp_subset_range c q
  choose! k hk U hU hs using fun z (hz : z ∉ Set.range q) ↦
    exists_section_of_notMem_range hpush.isPushout hX hZ ha hLA hq hjq hz
  have hqc : IsCompact (Set.range q)ᶜ := TopologicalSpace.NoetherianSpace.isCompact _
  obtain ⟨t, ht, htU⟩ := hqc.elim_nhds_subcover (fun z ↦ (U z : Set Z))
    fun z hz ↦ (U z).isOpen.mem_nhds (hU z hz)
  refine ⟨insert (p ^ N) (t.image k), ?_, fun x ↦ ?_⟩
  · simpa [(Fact.out : p.Prime).pos] using fun z hz ↦ hk z (ht z hz)
  obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ :=
    (TopCat.range_union_range_of_isPushout hpush.isPushout_base).ge (Set.mem_univ x)
  · obtain ⟨s, hs, -⟩ := hN y
    exact ⟨p ^ N, Finset.mem_insert_self _ _, _, mk_objTensorPow _ _, s, hs⟩
  by_cases hy : g y ∈ Set.range q
  · -- The fibre of `g` through `y` meets the image of `T`, where sections come from `V₁`.
    obtain ⟨w, hw⟩ := hy
    obtain ⟨τ, rfl⟩ := c.surjective w
    obtain ⟨s, hs, hs'⟩ := hN (j₁ τ)
    refine ⟨p ^ N, Finset.mem_insert_self _ _, _, mk_objTensorPow _ _, s, hs' (j₂ τ) y ?_ ?_⟩
    · rw [← hw, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hcq]
    · rwa [← Scheme.Hom.comp_apply, ← hpush.w, Scheme.Hom.comp_apply]
  · -- The other points of `V₂` are covered by the finitely many opens `U z`.
    obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.mp (htU hy)
    obtain ⟨M, hM, s, hs⟩ := hs z (ht z hz)
    exact ⟨k z, Finset.mem_insert_of_mem (Finset.mem_image_of_mem k hz), M, hM, s, hs y hyz⟩

/-- **Keel's gluing theorem for a pushout.** Let `X` be a scheme of characteristic `p`, the
geometric pushout of `V₁` and `V₂` along `T`. Suppose that a positive power of `b` on `V₂` is the
pullback along `g : V₂ ⟶ Z` of an ample class on a scheme `Z` proper over a Noetherian ring, and
that `T ⟶ Z` is a contraction followed by a finite universally injective morphism. Then `b` is
semiample exactly when its restriction to `V₁` is. -/
theorem isSemiample_iff_pullback_of_isGeometricPushout [IsContraction c] [IsFinite q]
    [UniversallyInjective q] (hpush : IsGeometricPushout j₁ j₂ i₁ i₂)
    (hX : (p : Γ(X, ⊤)) = 0) (f : Z ⟶ Spec (.of R)) [IsProper f] (hcq : c ≫ q = j₂ ≫ g)
    {b : LineBundleClass X} {a : LineBundleClass Z} (ha : a.IsAmple) {n : ℕ} (hn : 0 < n)
    (hba : pullback i₂ b ^ n = pullback g a) :
    b.IsSemiample ↔ (pullback i₁ b).IsSemiample := by
  refine ⟨fun h ↦ h.pullback i₁, fun hb ↦ ?_⟩
  -- Replace `Z` by its closed subscheme where `p` vanishes, through which `g` and `q` factor.
  have hW : (p : Γ(W, ⊤)) = 0 := (ConcreteCategory.bijective_of_isIso (c.app ⊤)).1 <| by
    rw [map_natCast, map_zero]
    exact natCast_eq_zero_of_hom (j₂ ≫ i₂) hX
  obtain ⟨Z₀, i, hi, hZ₀, hfac⟩ := Z.exists_isClosedImmersion_natCast_eq_zero p
  obtain ⟨g₀, rfl⟩ := hfac g (natCast_eq_zero_of_hom i₂ hX)
  obtain ⟨q₀, rfl⟩ := hfac q hW
  have : IsFinite q₀ := .of_comp q₀ i
  have : UniversallyInjective q₀ := .of_comp q₀ i
  have hcq₀ : c ≫ q₀ = j₂ ≫ g₀ := by simpa only [← cancel_mono i, Category.assoc] using hcq
  exact isSemiample_of_isGeometricPushout hpush hX (i ≫ f) hZ₀ hcq₀ (ha.pullback i) hn
    (by rw [hba, pullback_comp]) hb

section ClosedSubschemes

variable {I J : X.IdealSheafData} {b : LineBundleClass X}

/-- **Keel's gluing theorem for a union of two closed subschemes.** Suppose that a positive power of
`b` on `V(J)` is the pullback along `g : V(J) ⟶ Z` of an ample class on a scheme `Z` proper over a
Noetherian ring, and that the restriction of `g` to the intersection `V(I ⊔ J)` is a contraction
followed by a finite universally injective morphism. If the union `V(I ⊓ J)` has characteristic `p`,
then `b` is semiample on it exactly when it is semiample on `V(I)`.

If `V(J)` is proper over a Noetherian ring and `b` is ample on it, one can take `g` and `c` to be
identities and `q` the closed immersion of the intersection. -/
theorem isSemiample_pullback_subschemeι_inf_iff (hIJ : (p : Γ((I ⊓ J).subscheme, ⊤)) = 0)
    {g : J.subscheme ⟶ Z} {c : (I ⊔ J).subscheme ⟶ W} [IsContraction c] [IsFinite q]
    [UniversallyInjective q] (f : Z ⟶ Spec (.of R)) [IsProper f]
    (hcq : c ≫ q = IdealSheafData.inclusion le_sup_right ≫ g) {a : LineBundleClass Z}
    (ha : a.IsAmple) {n : ℕ} (hn : 0 < n) (hba : pullback J.subschemeι b ^ n = pullback g a) :
    (pullback (I ⊓ J).subschemeι b).IsSemiample ↔ (pullback I.subschemeι b).IsSemiample := by
  rw [isSemiample_iff_pullback_of_isGeometricPushout
    (IdealSheafData.isGeometricPushout_inclusion I J) hIJ f hcq ha hn
    (by rw [pullback_comp, IdealSheafData.inclusion_subschemeι, hba]),
    pullback_comp, IdealSheafData.inclusion_subschemeι]

/-- **Keel's gluing theorem for a finite union.** Let `V(K 0) ⊆ ⋯ ⊆ V(K n)` be closed subschemes
where `V(K (i + 1))` is the union of `V(K i)` and `V(J i)`. Suppose that on each `V(J i)` a positive
power of `b` is the pullback of an ample class along a morphism `g i : V(J i) ⟶ Z i` to a scheme
proper over a Noetherian ring, and that the restriction of `g i` to the intersection of `V(J i)`
with the preceding union `V(K i)` is a contraction followed by a finite universally injective
morphism. If `V(K n)` has characteristic `p`, then `b` is semiample on it exactly when it is
semiample on `V(K 0)`. -/
theorem isSemiample_pullback_subschemeι_last_iff {n : ℕ}
    {K : Fin (n + 1) → X.IdealSheafData} {J : Fin n → X.IdealSheafData}
    (hp : (p : Γ((K (Fin.last n)).subscheme, ⊤)) = 0)
    (hK : ∀ i, K i.succ = K i.castSucc ⊓ J i) {Z W : Fin n → Scheme.{u}}
    {g : ∀ i, (J i).subscheme ⟶ Z i} {c : ∀ i, (K i.castSucc ⊔ J i).subscheme ⟶ W i}
    {q : ∀ i, W i ⟶ Z i} [∀ i, IsContraction (c i)] [∀ i, IsFinite (q i)]
    [∀ i, UniversallyInjective (q i)] (f : ∀ i, Z i ⟶ Spec (.of R)) [∀ i, IsProper (f i)]
    (hcq : ∀ i, c i ≫ q i = IdealSheafData.inclusion le_sup_right ≫ g i)
    {a : ∀ i, LineBundleClass (Z i)} (ha : ∀ i, (a i).IsAmple) {m : Fin n → ℕ} (hm : ∀ i, 0 < m i)
    (hba : ∀ i, pullback (J i).subschemeι b ^ m i = pullback (g i) (a i)) :
    (pullback (K (Fin.last n)).subschemeι b).IsSemiample ↔
      (pullback (K 0).subschemeι b).IsSemiample := by
  have hanti : Antitone K := Fin.antitone_iff_succ_le.mpr fun i ↦ (hK i).trans_le inf_le_left
  -- Each `V(K i)` is a closed subscheme of `V(K n)`, so `p` vanishes on it.
  have hpK (i) : (p : Γ((K i).subscheme, ⊤)) = 0 :=
    natCast_eq_zero_of_hom (IdealSheafData.inclusion (hanti (Fin.le_last i))) hp
  induction Fin.last n using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [hK]
    exact (isSemiample_pullback_subschemeι_inf_iff (hK i ▸ hpK i.succ) (f i) (hcq i) (ha i) (hm i)
      (hba i)).trans ih

end ClosedSubschemes

end LineBundleClass

end TauCeti.AlgebraicGeometry
