/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Basic
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.LiftingProperties.Over
import TauCeti.AlgebraicGeometry.AbelianVariety.Dimension.Zero
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Dimension
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.SubgroupQuotient
import TauCeti.AlgebraicGeometry.AbelianVariety.PoincareReducibility
import TauCeti.CategoryTheory.Monoidal.Grp.KernelPair

/-!
# The quotient of an abelian variety by an abelian subvariety

Let `i : C ⟶ B` be the inclusion of an abelian subvariety of an abelian variety `B` over a field
`K`, that is, a homomorphism which is a closed immersion. This file constructs the quotient `B / C`
(`TauCeti.AlgebraicGeometry.AbelianVariety.subvarietyQuotient`), an abelian variety over `K` with a
surjective homomorphism `B ⟶ B / C`
(`TauCeti.AlgebraicGeometry.AbelianVariety.subvarietyQuotientπ`) whose scheme-theoretic kernel is
`C` (`TauCeti.AlgebraicGeometry.AbelianVariety.isPullback_subvarietyQuotientπ`). A homomorphism out
of `B` factors through `B / C` exactly when it vanishes on `C`, and then uniquely
(`TauCeti.AlgebraicGeometry.AbelianVariety.subvarietyQuotientDesc`).

The universal property and the uniqueness of the quotient are proved for any surjective homomorphism
`q : B ⟶ Q` with a given scheme-theoretic kernel `i : H ⟶ B`, which is expressed by the cartesian
square

```
H --i--> B
|        |
v        v q
0 -----> Q
```

over `Spec K`. Here `H` can be any scheme over `K`, for instance the finite kernel of an isogeny.
For such a `q`:

* a homomorphism `g : B ⟶ A` factors through `q` if and only if `i ≫ g = 1`, and the factorization
  is unique (`TauCeti.AlgebraicGeometry.AbelianVariety.existsUnique_comp_eq_iff_of_isPullback`);
* `q` is determined by `i` up to a unique isomorphism under `B`
  (`TauCeti.AlgebraicGeometry.AbelianVariety.existsUnique_iso_comp_eq_of_isPullback`).

If the kernel of `q` is an abelian subvariety `C`, then `Q` is therefore isomorphic to `B / C`, and:

* `dim C + dim Q = dim B`
  (`TauCeti.AlgebraicGeometry.AbelianVariety.dim_add_dim_of_isPullback`);
* the scheme-theoretic kernel of the base change of `q` along a field extension `L / K` is `C_L`
  (`TauCeti.AlgebraicGeometry.AbelianVariety.isPullback_toOverHom_baseChange`), and the formation of
  `B / C` commutes with field extension
  (`TauCeti.AlgebraicGeometry.AbelianVariety.existsUnique_subvarietyQuotient_baseChange_iso`);
* if `j : D ⟶ B` is a complement of `C`, a homomorphism for which the addition map `C × D ⟶ B` is an
  isogeny, then `j ≫ q : D ⟶ Q` is an isogeny with kernel `C ×_B D`
  (`TauCeti.AlgebraicGeometry.AbelianVariety.isIsogeny_comp_of_isPullback`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.isPullback_snd_comp_of_isPullback`). This identifies
  `B / C` with the quotient of `D` by the finite group scheme `C ∩ D`.

The group law on homomorphisms is written multiplicatively, so `i ≫ g = 1` says that `g` vanishes
on `C`. For `i : H ⟶ B` a morphism of schemes over `K`, it is an equation between `K`-morphisms
`H ⟶ A`.

## The construction

By Poincaré's reducibility theorem `C` has a complement `D` in `B`
(`TauCeti.AlgebraicGeometry.AbelianVariety.exists_isClosedImmersion_isIsogeny_prod`). The kernel `H`
of the addition map `C × D ⟶ B` is finite, and the second projection embeds it in `D`, with image
`C ∩ D`. The quotient of `D` by `H` exists as `H` is finite, and the composite
`C × D ⟶ D ⟶ D / H` vanishes on `H`, so it factors through a homomorphism `q : B ⟶ D / H`. A point
of `B` is, after a faithfully flat base change, a sum of points of `C` and `D`, so if `q` maps it to
zero, then it lies in `C` after that base change, and hence before it.

## References

* J. S. Milne, *Abelian Varieties* (2008), Chapter I, §8, Proposition 8.10, for quotients by finite
  subgroup schemes, and §10, Proposition 10.1, for the complement.
* D. Mumford, *Abelian Varieties*, §12 and §19, Theorem 1.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom

variable {K : Type u} [Field K] {A B C D Q : AbelianVariety K}

/-- The dimension of an abelian variety is finite, so it can be cancelled in sums. -/
private theorem dim_add_cancel (A : AbelianVariety K) {x y : WithBot ℕ∞}
    (h : A.dim + x = A.dim + y) : x = y := by
  rw [← finrank_tangentSpace_eq_dim A] at h
  exact ENat.WithBot.natCast_add_cancel.mp h

/-! ### Surjective homomorphisms with a given kernel -/

section Kernel

variable {H : Over (Spec (.of K))} {i : H ⟶ B.toOver} {q : B ⟶ Q}

/-- A homomorphism vanishes on its scheme-theoretic kernel. -/
theorem comp_eq_one_of_isPullback (h : IsPullback i (toUnit H) (Hom.toOverHom q) η[Q.toOver]) :
    i ≫ Hom.toOverHom q = 1 :=
  h.w.trans Hom.one_def.symm

/-- **The universal property of the quotient by a kernel.** Let `q : B ⟶ Q` be a surjective
homomorphism of abelian varieties with scheme-theoretic kernel `i : H ⟶ B`. A homomorphism
`g : B ⟶ A` factors through `q` if and only if it vanishes on `H`, and the factorization is then
unique. -/
theorem existsUnique_comp_eq_iff_of_isPullback [Surjective (Hom.toSchemeHom q)]
    (h : IsPullback i (toUnit H) (Hom.toOverHom q) η[Q.toOver]) (g : B ⟶ A) :
    (∃! g' : Q ⟶ A, q ≫ g' = g) ↔ i ≫ Hom.toOverHom g = 1 :=
  existsUnique_comp_eq_iff_comp_eq_one q i
    (isKernelPair_rightTranslationAlong_of_isPullback_one _ _ h) g

/-- **Quotients by a kernel are unique up to unique isomorphism.** If `q : B ⟶ Q` and
`q' : B ⟶ Q'` are surjective homomorphisms of abelian varieties with the same scheme-theoretic
kernel `i : H ⟶ B`, then there is exactly one isomorphism `e : Q ≅ Q'` with `q ≫ e.hom = q'`. -/
theorem existsUnique_iso_comp_eq_of_isPullback {Q' : AbelianVariety K} {q' : B ⟶ Q'}
    [Surjective (Hom.toSchemeHom q)] [Surjective (Hom.toSchemeHom q')]
    (h : IsPullback i (toUnit H) (Hom.toOverHom q) η[Q.toOver])
    (h' : IsPullback i (toUnit H) (Hom.toOverHom q') η[Q'.toOver]) :
    ∃! e : Q ≅ Q', q ≫ e.hom = q' := by
  have hq := comp_eq_one_of_isPullback h
  have hq' := comp_eq_one_of_isPullback h'
  obtain ⟨g, hg, hg_unique⟩ := (existsUnique_comp_eq_iff_of_isPullback h q').mpr hq'
  obtain ⟨g', hg', -⟩ := (existsUnique_comp_eq_iff_of_isPullback h' q).mpr hq
  refine ⟨⟨g, g', ((existsUnique_comp_eq_iff_of_isPullback h q).mpr hq).unique ?_ ?_,
    ((existsUnique_comp_eq_iff_of_isPullback h' q').mpr hq').unique ?_ ?_⟩, hg,
    fun e he ↦ Iso.ext (hg_unique e.hom he)⟩
  · rw [← Category.assoc, hg, hg']
  · exact Category.comp_id q
  · rw [← Category.assoc, hg', hg]
  · exact Category.comp_id q'

/-- If `i : H ⟶ B` is the scheme-theoretic kernel of `q : B ⟶ Q`, then for every homomorphism
`j : D ⟶ B` the scheme-theoretic kernel of `j ≫ q` is the fibre product `H ×_B D`. For abelian
subvarieties `H` and `D` of `B` this is the intersection `H ∩ D`. -/
theorem isPullback_snd_comp_of_isPullback
    (h : IsPullback i (toUnit H) (Hom.toOverHom q) η[Q.toOver]) (j : D ⟶ B) :
    IsPullback (pullback.snd i (Hom.toOverHom j)) (toUnit _) (Hom.toOverHom (j ≫ q))
      η[Q.toOver] := by
  have h' := (IsPullback.of_hasPullback i (Hom.toOverHom j)).paste_horiz h.flip
  rw [← Hom.toOverHom_comp, comp_toUnit] at h'
  exact h'.flip

end Kernel

/-! ### Construction -/

section Construction

variable (i : C ⟶ B) (j : D ⟶ B)

/-- Let `q` be a homomorphism that vanishes on `C`, and `j : D ⟶ B` a homomorphism such that `C` and
`D` generate `B`. If every point `d` of `D` with `q (j d) = 0` satisfies `j d ∈ C`, then `C` is the
kernel of `q`. -/
private theorem isPullback_of_forall_exists_comp_eq [IsClosedImmersion (Hom.toSchemeHom i)]
    {q : B ⟶ Q} (hiq : i ≫ q = 1)
    [Surjective (Hom.toSchemeHom ((prod.fst C D ≫ i) * (prod.snd C D ≫ j)))]
    (hj : ∀ (T : Over (Spec (.of K))) (d : T ⟶ D.toOver),
      d ≫ Hom.toOverHom j ≫ Hom.toOverHom q = 1 →
        ∃ c : T ⟶ C.toOver, c ≫ Hom.toOverHom i = d ≫ Hom.toOverHom j) :
    IsPullback (Hom.toOverHom i) (toUnit C.toOver) (Hom.toOverHom q) η[Q.toOver] := by
  have : Mono (Hom.toOverHom i) := Over.mono_of_mono_left _
  have hiq' : Hom.toOverHom i ≫ Hom.toOverHom q = 1 := by
    rw [← Hom.toOverHom_comp, hiq, Hom.toOverHom_one]
  set φ := (prod.fst C D ≫ i) * (prod.snd C D ≫ j) with hφ
  have := flat_of_surjective φ
  refine IsPullback.mk' (by rw [hiq', Hom.one_def]) (fun T a b hab _ ↦ (cancel_mono _).mp hab)
    fun T b u hb ↦ ?_
  have hb' : b ≫ Hom.toOverHom q = 1 := by rw [hb, Hom.one_def, Subsingleton.elim u (toUnit T)]
  -- After base change along the cover `p`, the point `b` of `B` is a sum of points of `C` and `D`.
  let T' := pullback b (Hom.toOverHom φ)
  let p : T' ⟶ T := pullback.fst _ _
  let x : T' ⟶ (prod C D).toOver := pullback.snd _ _
  have hpx : p ≫ b = x ≫ Hom.toOverHom φ := pullback.condition
  have hpull : IsPullback p.left x.left b.left (Hom.toSchemeHom φ) :=
    (IsPullback.of_hasPullback b (Hom.toOverHom φ)).map (Over.forget _)
  have : QuasiCompact p.left := MorphismProperty.of_isPullback hpull.flip inferInstance
  have : Surjective p.left := MorphismProperty.of_isPullback hpull.flip inferInstance
  have : Flat p.left := MorphismProperty.of_isPullback hpull.flip inferInstance
  have hx : p ≫ b = ((x ≫ Hom.toOverHom (prod.fst C D)) ≫ Hom.toOverHom i) *
      ((x ≫ Hom.toOverHom (prod.snd C D)) ≫ Hom.toOverHom j) := by
    simp only [hpx, hφ, Hom.toOverHom_mul, Hom.toOverHom_comp, MonObj.comp_mul, Category.assoc]
  obtain ⟨c, hc⟩ := hj T' (x ≫ Hom.toOverHom (prod.snd C D)) (by
    have h := congrArg (· ≫ Hom.toOverHom q) hx
    simpa [MonObj.mul_comp, hb', hiq'] using h.symm)
  -- So `p ≫ b` factors through `i`, and `b` does as well, since `p` is a strong epimorphism.
  have sq : CommSq ((x ≫ Hom.toOverHom (prod.fst C D)) * c) p (Hom.toOverHom i) b :=
    ⟨by rw [MonObj.mul_comp, hc, hx]⟩
  have : HasLiftingProperty p (Hom.toOverHom i) := .over _ _
  exact ⟨sq.lift, sq.fac_right, Subsingleton.elim _ _⟩

/-- A point `x` of the kernel of the addition map `C × D ⟶ B` has components `c` and `d` with
`i c + j d = 0`. -/
private theorem comp_kernel_ι_mul_eq_one {φ : prod C D ⟶ B}
    (hφ : φ = (prod.fst C D ≫ i) * (prod.snd C D ≫ j)) {T : Over (Spec (.of K))}
    (x : T ⟶ (kernel φ.hom.hom).X) :
    (((x ≫ (kernel.ι φ.hom.hom).hom.hom) ≫ Hom.toOverHom (prod.fst C D)) ≫ Hom.toOverHom i) *
      (((x ≫ (kernel.ι φ.hom.hom).hom.hom) ≫ Hom.toOverHom (prod.snd C D)) ≫ Hom.toOverHom j) =
        1 := by
  have h : (x ≫ (kernel.ι φ.hom.hom).hom.hom) ≫ Hom.toOverHom φ = 1 := by
    rw [toOverHom_eq_forget₂Grp_map, CommGrp.forget₂Grp_map_hom, Category.assoc,
      GroupScheme.kernel_ι_comp_hom, MonObj.comp_one]
  simpa only [hφ, Hom.toOverHom_mul, Hom.toOverHom_comp, MonObj.comp_mul, Category.assoc] using h

/-- The second projection embeds the kernel of the addition map `C × D ⟶ B` in `D`. -/
private theorem mono_kernel_ι_comp_snd [IsClosedImmersion (Hom.toSchemeHom i)]
    {φ : prod C D ⟶ B} (hφ : φ = (prod.fst C D ≫ i) * (prod.snd C D ≫ j)) :
    Mono ((kernel.ι φ.hom.hom).hom.hom ≫ Hom.toOverHom (prod.snd C D)) := by
  have : Mono (Hom.toOverHom i) := Over.mono_of_mono_left _
  refine ⟨fun {T} x y hxy ↦ ?_⟩
  rw [← Category.assoc, ← Category.assoc] at hxy
  have hfst : (x ≫ (kernel.ι φ.hom.hom).hom.hom) ≫ Hom.toOverHom (prod.fst C D) =
      (y ≫ (kernel.ι φ.hom.hom).hom.hom) ≫ Hom.toOverHom (prod.fst C D) := by
    rw [← cancel_mono (Hom.toOverHom i)]
    exact _root_.mul_right_cancel ((comp_kernel_ι_mul_eq_one i j hφ x).trans
      (hxy ▸ comp_kernel_ι_mul_eq_one i j hφ y).symm)
  rw [← cancel_mono (kernel.ι φ.hom.hom).hom.hom, ← cancel_mono (eqToHom (prod_toOver C D))]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simpa only [prod.toOverHom_fst, Category.assoc] using hfst
  · simpa only [prod.toOverHom_snd, Category.assoc] using hxy

/-- **Quotients by abelian subvarieties exist.** For an abelian subvariety `i : C ⟶ B` there is a
surjective homomorphism `q : B ⟶ Q` of abelian varieties with scheme-theoretic kernel `C`, and
`dim C + dim Q = dim B`. -/
private theorem exists_surjective_isPullback [IsClosedImmersion (Hom.toSchemeHom i)] :
    ∃ (Q : AbelianVariety K) (q : B ⟶ Q), Surjective (Hom.toSchemeHom q) ∧
      IsPullback (Hom.toOverHom i) (toUnit C.toOver) (Hom.toOverHom q) η[Q.toOver] ∧
        C.dim + Q.dim = B.dim := by
  -- `D` is a complement of `C`, so that the addition map `φ : C × D ⟶ B` is an isogeny.
  obtain ⟨D, j, -, hφ⟩ := exists_isClosedImmersion_isIsogeny_prod i inferInstance
  let φ : prod C D ⟶ B := (prod.fst C D ≫ i) * (prod.snd C D ≫ j)
  have := hφ.surjective
  have : IsFinite φ.hom.hom.hom.hom.left := by
    rw [← toSchemeHom_eq_hom_hom_hom_hom_left]
    exact hφ.isFinite
  -- The kernel `H` of `φ` is embedded in `D` by `e`.
  let k : (kernel φ.hom.hom).X ⟶ (prod C D).toOver := (kernel.ι φ.hom.hom).hom.hom
  let e : (kernel φ.hom.hom).X ⟶ D.toOver := k ≫ Hom.toOverHom (prod.snd C D)
  have : Mono e := mono_kernel_ι_comp_snd i j rfl
  obtain ⟨Q, π, hπ, hker⟩ := exists_isIsogeny_isKernelPair D e
  have := hπ.surjective
  have hker' := isPullback_one_of_isKernelPair_rightTranslationAlong e _ hker
  rw [IsMonHom.one_hom] at hker'
  -- The composite `C × D ⟶ D ⟶ Q` is trivial on `H`, so it descends to `q : B ⟶ Q`.
  obtain ⟨q, hq, -⟩ : ∃! q : B ⟶ Q, φ ≫ q = prod.snd C D ≫ π := by
    refine (existsUnique_comp_eq_iff_of_isPullback (i := k) (q := φ)
      (GroupScheme.isPullback_kernel_hom φ.hom.hom) _).mpr ?_
    rw [Hom.toOverHom_comp, ← Category.assoc]
    exact hker'.w.trans Hom.one_def.symm
  have hiq : i ≫ q = 1 := by
    have h : prod.lift (𝟙 C) (1 : C ⟶ D) ≫ φ = i := by simp [φ, Hom.comp_mul]
    rw [← h, Category.assoc, hq, prod.lift_snd_assoc, Hom.one_comp]
  have hjq : j ≫ q = π := by
    have h : prod.lift (1 : D ⟶ C) (𝟙 D) ≫ φ = j := by simp [φ, Hom.comp_mul]
    rw [← h, Category.assoc, hq, prod.lift_snd_assoc, Category.id_comp]
  refine ⟨Q, q, ?_, isPullback_of_forall_exists_comp_eq i j hiq fun T d hd ↦ ?_, ?_⟩
  · have : Surjective (Hom.toSchemeHom j ≫ Hom.toSchemeHom q) := by
      rwa [← Hom.toSchemeHom_comp, hjq]
    exact Surjective.of_comp (Hom.toSchemeHom j) _
  · rw [← Hom.toOverHom_comp, hjq, Hom.one_def] at hd
    obtain ⟨y, hy⟩ : ∃ y, (y ≫ k) ≫ Hom.toOverHom (prod.snd C D) = d :=
      ⟨hker'.lift d _ hd, (Category.assoc _ _ _).trans (hker'.lift_fst _ _ _)⟩
    refine ⟨((y ≫ k) ≫ Hom.toOverHom (prod.fst C D))⁻¹, ?_⟩
    rw [GrpObj.inv_comp, inv_eq_iff_mul_eq_one, ← hy]
    exact comp_kernel_ι_mul_eq_one i j rfl y
  · rw [← hπ.dim_eq, ← dim_prod, hφ.dim_eq]

end Construction

/-! ### Surjective homomorphisms whose kernel is an abelian subvariety -/

section IsPullback

variable {i : C ⟶ B} {q : B ⟶ Q}

/-- **The dimension of a quotient.** If `q : B ⟶ Q` is a surjective homomorphism of abelian
varieties whose scheme-theoretic kernel is an abelian subvariety `C` of `B`, then
`dim C + dim Q = dim B`. -/
theorem dim_add_dim_of_isPullback [Surjective (Hom.toSchemeHom q)]
    (h : IsPullback (Hom.toOverHom i) (toUnit C.toOver) (Hom.toOverHom q) η[Q.toOver]) :
    C.dim + Q.dim = B.dim := by
  have : IsClosedImmersion (Hom.toSchemeHom i) :=
    MorphismProperty.of_isPullback (h.map (Over.forget _)).flip
      (inferInstanceAs (IsClosedImmersion η[Q.toOver].left))
  obtain ⟨Q', q', _, h', hdim⟩ := exists_surjective_isPullback i
  obtain ⟨e, -, -⟩ := existsUnique_iso_comp_eq_of_isPullback h h'
  rw [(isIsogeny_of_isIso e.hom).dim_eq, hdim]

/-- **Quotients by abelian subvarieties commute with field extension.** If `C` is the
scheme-theoretic kernel of `q : B ⟶ Q`, then `C_L` is the scheme-theoretic kernel of
`q_L : B_L ⟶ Q_L` for every field extension `L / K`. -/
theorem isPullback_toOverHom_baseChange (L : Type u) [Field L] [Algebra K L]
    (h : IsPullback (Hom.toOverHom i) (toUnit C.toOver) (Hom.toOverHom q) η[Q.toOver]) :
    IsPullback (Hom.toOverHom (Hom.baseChange i L)) (toUnit (C.baseChange L).toOver)
      (Hom.toOverHom (Hom.baseChange q L)) η[(Q.baseChange L).toOver] := by
  let F := Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))
  refine (h.map F).of_iso (eqToIso (baseChange_toOver C L).symm)
    (eqToIso (baseChange_toOver B L).symm) (Functor.Monoidal.εIso F).symm
    (eqToIso (baseChange_toOver Q L).symm) ?_ (Subsingleton.elim _ _) ?_ ?_
  · simp [F]
  · simp [F]
  · rw [Iso.symm_hom, Iso.eq_inv_comp, ← cancel_mono (eqToHom (baseChange_toOver Q L))]
    simp [F]

/-- **The quotient as an isogeny quotient of a complement.** Let `q : B ⟶ Q` be a surjective
homomorphism of abelian varieties with scheme-theoretic kernel `i : C ⟶ B`, and `j : D ⟶ B` a
homomorphism for which the addition map `C × D ⟶ B` is an isogeny. Then `j ≫ q : D ⟶ Q` is an
isogeny. Its kernel is given by `isPullback_snd_comp_of_isPullback`. -/
theorem isIsogeny_comp_of_isPullback [Surjective (Hom.toSchemeHom q)]
    (h : IsPullback (Hom.toOverHom i) (toUnit C.toOver) (Hom.toOverHom q) η[Q.toOver])
    {j : D ⟶ B} (hj : IsIsogeny ((prod.fst C D ≫ i) * (prod.snd C D ≫ j))) :
    IsIsogeny (j ≫ q) := by
  have := hj.surjective
  have : Surjective (Hom.toSchemeHom (j ≫ q)) := by
    have hq : ((prod.fst C D ≫ i) * (prod.snd C D ≫ j)) ≫ q = prod.snd C D ≫ j ≫ q := by
      rw [Hom.mul_comp, Category.assoc, Category.assoc,
        Hom.toOverHom_comp_toOverHom_eq_one_iff.mp (comp_eq_one_of_isPullback h), Hom.comp_one,
        _root_.one_mul]
    have hs : Surjective (Hom.toSchemeHom (((prod.fst C D ≫ i) * (prod.snd C D ≫ j)) ≫ q)) := by
      rw [Hom.toSchemeHom_comp]
      infer_instance
    rw [hq, Hom.toSchemeHom_comp] at hs
    exact Surjective.of_comp (Hom.toSchemeHom (prod.snd C D)) _
  refine isIsogeny_of_surjective_of_dim_eq (j ≫ q) ?_
  exact dim_add_cancel C (by rw [← dim_prod, hj.dim_eq, dim_add_dim_of_isPullback h])

end IsPullback

/-! ### The quotient -/

section Quotient

variable (i : C ⟶ B) [IsClosedImmersion (Hom.toSchemeHom i)]

/-- The quotient `B / C` of an abelian variety `B` by an abelian subvariety `i : C ⟶ B`. -/
noncomputable def subvarietyQuotient : AbelianVariety K :=
  (exists_surjective_isPullback i).choose

/-- The quotient homomorphism `B ⟶ B / C`. -/
noncomputable def subvarietyQuotientπ : B ⟶ subvarietyQuotient i :=
  (exists_surjective_isPullback i).choose_spec.choose

/-- The quotient homomorphism `B ⟶ B / C` is surjective. -/
instance surjective_subvarietyQuotientπ : Surjective (Hom.toSchemeHom (subvarietyQuotientπ i)) :=
  (exists_surjective_isPullback i).choose_spec.choose_spec.1

/-- The scheme-theoretic kernel of the quotient homomorphism `B ⟶ B / C` is `C`. -/
theorem isPullback_subvarietyQuotientπ :
    IsPullback (Hom.toOverHom i) (toUnit C.toOver) (Hom.toOverHom (subvarietyQuotientπ i))
      η[(subvarietyQuotient i).toOver] :=
  (exists_surjective_isPullback i).choose_spec.choose_spec.2.1

/-- The quotient homomorphism `B ⟶ B / C` vanishes on `C`. -/
@[reassoc (attr := simp)]
theorem comp_subvarietyQuotientπ : i ≫ subvarietyQuotientπ i = 1 :=
  Hom.toOverHom_comp_toOverHom_eq_one_iff.mp
    (comp_eq_one_of_isPullback (isPullback_subvarietyQuotientπ i))

/-- The dimension of the quotient: `dim C + dim (B / C) = dim B`. -/
theorem dim_add_dim_subvarietyQuotient : C.dim + (subvarietyQuotient i).dim = B.dim :=
  dim_add_dim_of_isPullback (isPullback_subvarietyQuotientπ i)

variable {i} in
/-- Homomorphisms out of `B / C` are determined by their composites with `B ⟶ B / C`. -/
@[ext]
theorem subvarietyQuotient_hom_ext {f g : subvarietyQuotient i ⟶ A}
    (h : subvarietyQuotientπ i ≫ f = subvarietyQuotientπ i ≫ g) : f = g :=
  ((existsUnique_comp_eq_iff_of_isPullback (isPullback_subvarietyQuotientπ i)
    (subvarietyQuotientπ i ≫ g)).mpr (Hom.toOverHom_comp_toOverHom_eq_one_iff.mpr
      (by rw [comp_subvarietyQuotientπ_assoc, Hom.one_comp]))).unique h rfl

/-- The homomorphism `B / C ⟶ A` induced by a homomorphism `g : B ⟶ A` that vanishes on `C`. -/
noncomputable def subvarietyQuotientDesc (g : B ⟶ A) (hg : i ≫ g = 1) : subvarietyQuotient i ⟶ A :=
  ((existsUnique_comp_eq_iff_of_isPullback (isPullback_subvarietyQuotientπ i) g).mpr
    (Hom.toOverHom_comp_toOverHom_eq_one_iff.mpr hg)).choose

/-- The homomorphism induced by `g` on `B / C` composes with `B ⟶ B / C` to `g`. -/
@[reassoc (attr := simp)]
theorem subvarietyQuotientπ_desc (g : B ⟶ A) (hg : i ≫ g = 1) :
    subvarietyQuotientπ i ≫ subvarietyQuotientDesc i g hg = g :=
  ((existsUnique_comp_eq_iff_of_isPullback (isPullback_subvarietyQuotientπ i) g).mpr
    (Hom.toOverHom_comp_toOverHom_eq_one_iff.mpr hg)).choose_spec.1

/-- **The formation of the quotient by an abelian subvariety commutes with field extension.** There
is exactly one isomorphism `B_L / C_L ≅ (B / C)_L` compatible with the homomorphisms from `B_L`. -/
theorem existsUnique_subvarietyQuotient_baseChange_iso (L : Type u) [Field L] [Algebra K L] :
    ∃! e : subvarietyQuotient (Hom.baseChange i L) ≅ (subvarietyQuotient i).baseChange L,
      subvarietyQuotientπ (Hom.baseChange i L) ≫ e.hom =
        Hom.baseChange (subvarietyQuotientπ i) L := by
  have : Surjective (Hom.toSchemeHom (Hom.baseChange (subvarietyQuotientπ i) L)) :=
    (baseChange_property_iff (subvarietyQuotientπ i) L @Surjective).mpr
      (MorphismProperty.overPullbackMap _ (Hom.toOverHom (subvarietyQuotientπ i)) inferInstance)
  exact existsUnique_iso_comp_eq_of_isPullback (isPullback_subvarietyQuotientπ _)
    (isPullback_toOverHom_baseChange L (isPullback_subvarietyQuotientπ i))

/-- The quotient homomorphism `B ⟶ B / C` is an isomorphism exactly when `C` is
zero-dimensional: `B / 0 = B`. -/
theorem isIso_subvarietyQuotientπ_iff : IsIso (subvarietyQuotientπ i) ↔ C.dim = 0 := by
  refine ⟨fun _ ↦ ?_, fun hC ↦ ?_⟩
  · have hdim := dim_add_dim_subvarietyQuotient i
    rw [(isIsogeny_of_isIso (subvarietyQuotientπ i)).dim_eq, add_comm] at hdim
    exact dim_add_cancel _ (hdim.trans (add_zero _).symm)
  · have hi : i ≫ 𝟙 B = 1 := ((isZero_iff_dim_eq_zero C).mpr hC).eq_of_src _ _
    exact ⟨subvarietyQuotientDesc i (𝟙 B) hi, subvarietyQuotientπ_desc i _ hi, by ext; simp⟩

/-- The quotient `B / C` is zero-dimensional exactly when `C` is all of `B`: `B / B = 0`. -/
theorem dim_subvarietyQuotient_eq_zero_iff : (subvarietyQuotient i).dim = 0 ↔ IsIso i := by
  have hdim := dim_add_dim_subvarietyQuotient i
  refine ⟨fun hQ ↦ ?_, fun _ ↦ ?_⟩
  · by_contra hi
    rw [hQ, add_zero] at hdim
    exact (dim_lt_of_isClosedImmersion_of_not_isIso i hi).ne hdim
  · rw [(isIsogeny_of_isIso i).dim_eq] at hdim
    exact dim_add_cancel B (hdim.trans (add_zero _).symm)

end Quotient

end TauCeti.AlgebraicGeometry.AbelianVariety
