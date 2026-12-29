/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.Modules.Localization
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GeneratingSections
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import TauCeti.Algebra.Group.Action.Pow
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.PowSections

/-!
# Sections of a module twisted by powers of a line bundle

Let `F` be an `𝒪_X`-module and `L` an `𝒪_X`-module with a section `e` over an open `U`. The maps
`t ↦ t ⊗ eⁿ` from `Γ(F, U)` to `Γ(F ⊗ Lⁿ, U)` (`Scheme.Modules.tmulRight` and
`Scheme.Modules.tensorPowSection`, in `TauCeti/AlgebraicGeometry/Modules/Tensor/Sections.lean`)
are bijective when `e` is a basis of `L` over `U`, for instance if `L` is an invertible sheaf and
`U` lies in the nonvanishing locus of `e`.

For a quasi-coherent `F` and an invertible `L`, this describes the sections of `F` over the
nonvanishing locus `X_s` of a section `s` of `L` over a quasi-compact quasi-separated open `U`
(Hartshorne, Lemma II.5.14; Stacks, Tag 01PW):

* a section `t` of `F` over `U` that vanishes on `X_s` satisfies `t ⊗ sⁿ = 0` for some `n`;
* for every section `t` of `F` over `X_s`, some `t ⊗ sⁿ` extends to a section of `F ⊗ Lⁿ` over
  `U`.

Together with the bijectivity of `t ↦ t ⊗ sⁿ` over `X_s`, these two statements express that
`Γ(X_s, F)` is the colimit of the modules `Γ(U, F ⊗ Lⁿ)` along `t ↦ t ⊗ s`; the colimit itself is
not constructed here. For the structure sheaf in place of `L` this is the localization
`Γ(X_f, F) = Γ(U, F)_f`
(`AlgebraicGeometry.Scheme.Modules.isLocalizedModule_basicOpenRestrict_of_qcqs`). Once `t ⊗ sⁿ`
extends, so does `t ⊗ sᵐ` for every `m ≥ n`, by tensoring the extension with `sᵐ⁻ⁿ`.

This gives Serre's theorem that a quasi-coherent sheaf of finite type becomes globally generated
after twisting by a high power of a line bundle (Hartshorne, Theorem II.5.17). Suppose that the
quasi-compact scheme `X` is covered by affine nonvanishing loci `X_s` of global sections of `L`, as
the standard opens `D₊(xᵢ)` cover projective space for `L = 𝒪(1)`. Over each `X_s`, finitely many
sections generate `F`, and once `n` is large, each of them, tensored with `sⁿ`, extends to a
global section of `F ⊗ Lⁿ`. These global sections generate `F ⊗ Lⁿ`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.bijective_tmulRight_tensorPowSection_of_le_nonvanishingLocus`:
  for an invertible sheaf `L`, `t ↦ t ⊗ eⁿ` is bijective over the nonvanishing locus of `e`.
* `AlgebraicGeometry.Scheme.Modules.exists_addMonoidHom_eq_iff_map_eq_tmulRight_tensorPowSection`:
  division by `sⁿ`, an additive map from `Γ(U, F ⊗ Lⁿ)` to `Γ(X_s, F)`, semilinear over the
  restriction of functions.
* `AlgebraicGeometry.Scheme.Modules.exists_tmulRight_tensorPowSection_eq_zero`: a section over a
  quasi-compact open vanishing on `X_s` is killed by tensoring with a power of `s`, hence with
  every sufficiently large one (`eventually_tmulRight_tensorPowSection_eq_zero`).
* `AlgebraicGeometry.Scheme.Modules.exists_map_eq_tmulRight_tensorPowSection`: on a quasi-compact
  quasi-separated open, `t ⊗ sⁿ` extends from `X_s` for every section `t` over `X_s` and some `n`.
* `AlgebraicGeometry.Scheme.Modules.eventually_exists_map_eq_tmulRight_tensorPowSection`: the
  extension exists for every sufficiently large `n`.
* `AlgebraicGeometry.Scheme.Modules.`
  `app_nonvanishingLocus_eq_zero_of_frequently_whiskerRight_tensorPow_app_eq_zero`: if the twists
  `φ ⊗ Lⁿ` of a morphism `φ : F ⟶ G` vanish on sections over a quasi-compact quasi-separated open
  for arbitrarily large `n`, then `φ` vanishes on sections over `X_s`.
* `AlgebraicGeometry.Scheme.Hom.eventually_exists_sum_smul_pullbackSectionsLE_eq_zero`: for a
  morphism `g : Y ⟶ X` and a quasi-compact open `V ⊆ g⁻¹ U`, a relation `∑ aᵢ g^*(xᵢ) = 0` over the
  nonvanishing locus in `V` of the pull-back of `s`, with `aᵢ` functions on `V` and `xᵢ` finitely
  many sections of `F` over `X_s`, lifts to a relation `∑ aᵢ g^*(yᵢ) = 0` over `V` with `yᵢ`
  extending `xᵢ ⊗ sⁿ` to the quasi-compact quasi-separated `U`, for every sufficiently large `n`.
* `AlgebraicGeometry.Scheme.Modules.eventually_exists_sum_smul_eq_zero`: the case of one scheme: on
  a quasi-compact quasi-separated open, a relation `∑ fᵢ xᵢ = 0` among finitely many sections of `F`
  over `X_s`, with coefficients functions on `U`, lifts to a relation among extensions of the
  `xᵢ ⊗ sⁿ`, for every sufficiently large `n`.
* `AlgebraicGeometry.Scheme.Modules.exists_forall_exists_map_eq_prod_pow_smul_tensorPowSection`:
  monomials in finitely many functions on `X_s` extend after multiplication by a power of `s` that
  is linear in their degree.
* `AlgebraicGeometry.Scheme.Modules.eventually_exists_generatingSections_tensor_tensorPow`:
  **Serre's theorem**: on a quasi-compact scheme covered by affine nonvanishing loci of global
  sections of `L`, every quasi-coherent sheaf `F` of finite type has `F ⊗ Lⁿ` generated by finitely
  many global sections for all large `n`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Lemma II.5.14 and
  Theorem II.5.17. The lifting of relations is not there: it follows from that lemma on `X`, `Y`.
* [The Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW).
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite TopologicalSpace TauCeti

namespace AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

variable {X : Scheme.{u}} (F : X.Modules) {L : X.Modules}

/-! ### Sections over the nonvanishing locus of a section of a line bundle -/

variable [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L]

/-- For an invertible sheaf `L` and a section `e` of `L` over `U` that vanishes nowhere on `U`,
tensoring with `eⁿ` is a bijection `Γ(F, U) → Γ(F ⊗ Lⁿ, U)` for every `n`. -/
theorem bijective_tmulRight_tensorPowSection_of_le_nonvanishingLocus {U : X.Opens}
    (e : Γ(L, U)) (h : U ≤ L.nonvanishingLocus e) (n : ℕ) :
    Function.Bijective (tmulRight F (tensorPowSection e n)) :=
  bijective_tmulRight_tensorPowSection F e (fun W i ↦ by
    simpa only [Category.comp_id] using (le_nonvanishingLocus_iff e (𝟙 U)).mp h W i) n

/-- Let `L` be invertible and `s` a section of `L` over `U`, with nonvanishing locus `X_s`. Over
`X_s`, tensoring with `sⁿ` is a bijection from the sections of `F` to the sections of `F ⊗ Lⁿ`. -/
theorem bijective_tmulRight_tensorPowSection_map_nonvanishingLocus {U : X.Opens} (s : Γ(L, U))
    (n : ℕ) :
    Function.Bijective (tmulRight F
      (tensorPowSection (L.presheaf.map (homOfLE (L.nonvanishingLocus_le s)).op s) n)) :=
  bijective_tmulRight_tensorPowSection_of_le_nonvanishingLocus F _
    ((nonvanishingLocus_map ..).ge.trans' (le_inf le_rfl le_rfl)) n

/-- **Division by a power of a section over its nonvanishing locus.** Let `L` be invertible and `s`
a section of `L` over `U`, with nonvanishing locus `X_s`. For every `n` there is an additive map `σ`
from the sections of `F ⊗ Lⁿ` over `U` to the sections of `F` over `X_s` such that `σ y = x` exactly
when `y` restricts to `x ⊗ sⁿ` on `X_s`, and `σ (r • y) = r|_{X_s} • σ y` for every function `r`
on `U`. -/
theorem exists_addMonoidHom_eq_iff_map_eq_tmulRight_tensorPowSection {U : X.Opens}
    (s : Γ(L, U)) (n : ℕ) :
    ∃ σ : Γ(F ⊗ tensorPow L n, U) →+ Γ(F, L.nonvanishingLocus s),
      (∀ y x, σ y = x ↔
        (F ⊗ tensorPow L n).presheaf.map (homOfLE (L.nonvanishingLocus_le s)).op y =
          tmulRight F
            (tensorPowSection (L.presheaf.map (homOfLE (L.nonvanishingLocus_le s)).op s) n) x) ∧
      ∀ (r : Γ(X, U)) y,
        σ (r • y) = X.presheaf.map (homOfLE (L.nonvanishingLocus_le s)).op r • σ y := by
  let e := LinearEquiv.ofBijective _
    (F.bijective_tmulRight_tensorPowSection_map_nonvanishingLocus s n)
  refine ⟨e.symm.toAddMonoidHom.comp ((F ⊗ tensorPow L n).presheaf.map
    (homOfLE (L.nonvanishingLocus_le s)).op).hom, fun y x ↦ ?_, fun r y ↦ ?_⟩
  · exact e.symm_apply_eq
  · exact (congrArg e.symm (Scheme.Modules.map_smul _ _ r y)).trans (e.symm.map_smul _ _)

/-- A quasi-compact open `U` is covered by finitely many affine opens `V i ≤ U`, each carrying a
section `e i` of `L` that vanishes nowhere on `V i`. -/
private theorem exists_finite_affine_cover_le_nonvanishingLocus {U : X.Opens}
    (hU : IsCompact (U : Set X)) :
    ∃ (ι : Type u) (_ : Finite ι) (V : ι → X.Opens) (e : ∀ i, Γ(L, V i)),
      (∀ i, IsAffineOpen (V i)) ∧ (∀ i, V i ≤ U) ∧ (∀ i, V i ≤ L.nonvanishingLocus (e i)) ∧
        U ≤ ⨆ i, V i := by
  -- Near each point of `U`, take an affine open inside `U` and inside a trivializing open.
  have H (x : U) : ∃ (A : X.Opens) (e : Γ(L, A)), IsAffineOpen A ∧ (x : X) ∈ A ∧ A ≤ U ∧
      A ≤ L.nonvanishingLocus e := by
    obtain ⟨V, t, hxV⟩ := exists_mem_trivialization L x
    obtain ⟨_, ⟨A, hA, rfl⟩, hxA, hAUV⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (show (x : X) ∈ ((U ⊓ V : X.Opens) : Set X) from ⟨x.property, hxV⟩) (U ⊓ V).isOpen
    have hAV : A ≤ V := fun y hy ↦ (hAUV hy).2
    refine ⟨A, L.presheaf.map (homOfLE hAV).op (trivializationGenerator L t), hA, hxA,
      fun y hy ↦ (hAUV hy).1, ?_⟩
    rw [nonvanishingLocus_map, nonvanishingLocus_trivializationGenerator]
    exact le_inf le_rfl hAV
  choose A e hA hxA hAU hAe using H
  obtain ⟨t, ht⟩ := hU.elim_finite_subcover (fun x : U ↦ (A x : Set X)) (fun x ↦ (A x).isOpen)
    fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxA ⟨x, hx⟩⟩
  refine ⟨t, inferInstance, fun i ↦ A i, fun i ↦ e i, fun i ↦ hA i, fun i ↦ hAU i,
    fun i ↦ hAe i, fun x hx ↦ ?_⟩
  obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (ht hx)
  exact Opens.mem_iSup.mpr ⟨⟨i, hi⟩, hxi⟩

/-- **Sections vanishing on the nonvanishing locus are killed by a power of the section**
(Hartshorne, Lemma II.5.14(a)). Let `F` be quasi-coherent and `L` invertible, let `s` be a section
of `L` over a quasi-compact open `U`, and let `t` be a section of `F` over `U` that vanishes on the
nonvanishing locus `X_s`. Then `t ⊗ sⁿ = 0` in `Γ(F ⊗ Lⁿ, U)` for some `n`. -/
theorem exists_tmulRight_tensorPowSection_eq_zero [F.IsQuasicoherent] {U : X.Opens}
    (hU : IsCompact (U : Set X)) (s : Γ(L, U)) (t : Γ(F, U))
    (ht : F.presheaf.map (homOfLE (L.nonvanishingLocus_le s)).op t = 0) :
    ∃ n : ℕ, tmulRight F (tensorPowSection s n) t = 0 := by
  obtain ⟨ι, _, V, e, hVa, hVU, hVe, hUV⟩ :=
    exists_finite_affine_cover_le_nonvanishingLocus (L := L) hU
  cases nonempty_fintype ι
  -- On each `V i`, write `s = f i • e i`; then `X_s ∩ V i` is the basic open set of `f i`.
  choose f hf using fun i ↦
    surjective_smul_of_le_nonvanishingLocus (hVe i) (L.presheaf.map (homOfLE (hVU i)).op s)
  beta_reduce at hf
  have hD (i : ι) : X.basicOpen (f i) ≤ L.nonvanishingLocus s :=
    (basicOpen_eq_inf_nonvanishingLocus _ s (hVe i) (hf i)).le.trans inf_le_right
  -- So the restriction of `t` to `V i` is killed by a power of `f i`.
  have H (i : ι) : ∃ n : ℕ, f i ^ n • F.presheaf.map (homOfLE (hVU i)).op t = 0 := by
    refine F.exists_pow_smul_eq_zero_of_isCompact (hVa i).isCompact _ _ ?_
    rw [basicOpenRestrict_apply]
    simpa only [map_zero, ← Functor.map_comp_apply, ← op_comp, homOfLE_comp] using
      congrArg (F.presheaf.map (homOfLE (hD i)).op) ht
  choose n hn using H
  refine ⟨Finset.univ.sup n, TopCat.Sheaf.eq_of_locally_eq'
    (⟨(F ⊗ tensorPow L _).presheaf, (F ⊗ tensorPow L _).isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
    V U (fun i ↦ homOfLE (hVU i)) hUV _ _ fun i ↦ ?_⟩
  -- The restriction maps of this sheaf are those of `F ⊗ Lⁿ`.
  change (F ⊗ tensorPow L _).presheaf.map _ _ = (F ⊗ tensorPow L _).presheaf.map _ _
  rw [map_zero, map_tmulRight_tensorPowSection, ← hf i, tmulRight_tensorPowSection_smul,
    pow_smul_eq_zero_of_le (Finset.le_sup (f := n) (Finset.mem_univ i)) (hn i), map_zero]

/-- Let `F` be quasi-coherent and `L` invertible, let `s` be a section of `L` over a quasi-compact
open `U`, and let `t` be a section of `F` over `U` that vanishes on the nonvanishing locus `X_s`.
Then `t ⊗ sⁿ = 0` in `Γ(F ⊗ Lⁿ, U)` for every sufficiently large `n`. -/
theorem eventually_tmulRight_tensorPowSection_eq_zero [F.IsQuasicoherent] {U : X.Opens}
    (hU : IsCompact (U : Set X)) (s : Γ(L, U)) (t : Γ(F, U))
    (ht : F.presheaf.map (homOfLE (L.nonvanishingLocus_le s)).op t = 0) :
    ∀ᶠ n in Filter.atTop, tmulRight F (tensorPowSection s n) t = 0 := by
  obtain ⟨m, hm⟩ := exists_tmulRight_tensorPowSection_eq_zero F hU s t ht
  rw [← Filter.map_add_atTop_eq_nat m, Filter.eventually_map]
  exact .of_forall fun k ↦ by rw [tmulRight_tensorPowSection_add, hm, map_zero, map_zero]

/-- **Sections over the nonvanishing locus extend after tensoring with a power of the section**
(Hartshorne, Lemma II.5.14(b)). Let `F` be quasi-coherent and `L` invertible, and let `s` be a
section of `L` over a quasi-compact quasi-separated open `U`. For every section `t` of `F` over the
nonvanishing locus `X_s`, there are `n` and a section of `F ⊗ Lⁿ` over `U` whose restriction to
`X_s` is `t ⊗ sⁿ`. -/
theorem exists_map_eq_tmulRight_tensorPowSection [F.IsQuasicoherent] {U : X.Opens}
    (hU : IsCompact (U : Set X)) (hU' : IsQuasiSeparated (U : Set X)) (s : Γ(L, U))
    (t : Γ(F, L.nonvanishingLocus s)) :
    ∃ (n : ℕ) (t' : Γ(F ⊗ tensorPow L n, U)),
      (F ⊗ tensorPow L n).presheaf.map (homOfLE (L.nonvanishingLocus_le s)).op t' =
        tmulRight F
          (tensorPowSection (L.presheaf.map (homOfLE (L.nonvanishingLocus_le s)).op s) n) t := by
  obtain ⟨ι, _, V, e, hVa, hVU, hVe, hUV⟩ :=
    exists_finite_affine_cover_le_nonvanishingLocus (L := L) hU
  cases nonempty_fintype ι
  -- On each `V i`, write `s = f i • e i`; then `X_s ∩ V i` is the basic open set of `f i`.
  choose f hf using fun i ↦
    surjective_smul_of_le_nonvanishingLocus (hVe i) (L.presheaf.map (homOfLE (hVU i)).op s)
  beta_reduce at hf
  have hDf (i : ι) : X.basicOpen (f i) = V i ⊓ L.nonvanishingLocus s :=
    basicOpen_eq_inf_nonvanishingLocus _ s (hVe i) (hf i)
  have hfD (i : ι) : X.basicOpen (f i) ≤ L.nonvanishingLocus s := (hDf i).le.trans inf_le_right
  -- On each affine `V i`, a common power `f i ^ N • t` extends to a section `y' i` over `V i`.
  obtain ⟨N, y', hy'⟩ := exists_pow_smul_eq_map_of_finite F hVa f hfD t
  -- On an overlap `V i ⊓ V j`, the basis sections differ by a function `u`, `e i = u • e j`, and
  -- then `f j = u * f i`.
  have hW (i j : ι) : V i ⊓ V j ≤ L.nonvanishingLocus
      (L.presheaf.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op (e j)) := by
    rw [nonvanishingLocus_map]
    exact le_inf le_rfl (inf_le_right.trans (hVe j))
  choose u hu using fun p : ι × ι ↦ surjective_smul_of_le_nonvanishingLocus (hW p.1 p.2)
    (L.presheaf.map (homOfLE (inf_le_left : V p.1 ⊓ V p.2 ≤ V p.1)).op (e p.1))
  beta_reduce at hu
  have hs (j : ι) {W : X.Opens} (k : W ⟶ V j) :
      X.presheaf.map k.op (f j) • L.presheaf.map k.op (e j) =
        L.presheaf.map (homOfLE (k.le.trans (hVU j))).op s := by
    rw [← L.map_smul, hf, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
    rfl
  have hfu (p : ι × ι) : X.presheaf.map (homOfLE inf_le_right).op (f p.2) =
      u p * X.presheaf.map (homOfLE inf_le_left).op (f p.1) := by
    apply injective_smul_of_le_nonvanishingLocus (hW p.1 p.2)
    beta_reduce
    rw [hs p.2, mul_comm, mul_smul, hu p, hs p.1]
  -- After transport to `e j`, the extensions `y' i` and `y' j` agree on `V i ⊓ V j ∩ X_s`, so
  -- they agree on `V i ⊓ V j` after multiplication by a power of `f j`.
  have hδ (p : ι × ι) := exists_pow_smul_sub_eq_zero F
    (hU' _ _ (hVU p.1) (V p.1).isOpen (hVa p.1).isCompact (hVU p.2) (V p.2).isOpen
      (hVa p.2).isCompact) (hDf p.1) (hDf p.2) (hfu p) (hy' p.1) (hy' p.2)
  choose m hm using hδ
  let M := Finset.univ.sup m
  let y'' (i : ι) : Γ(F, V i) := f i ^ M • y' i
  -- The sections `y'' i ⊗ (e i)^(N + M)` are compatible, so they glue to a section over `U`.
  let z (i : ι) : Γ(F ⊗ tensorPow L (N + M), V i) :=
    tmulRight F (tensorPowSection (e i) (N + M)) (y'' i)
  have hc : TopCat.Presheaf.IsCompatible (F ⊗ tensorPow L (N + M)).presheaf V z := by
    intro i j
    have h := pow_smul_eq_zero_of_le (Finset.le_sup (f := m) (Finset.mem_univ (i, j)))
      (hm (i, j))
    rw [smul_sub, sub_eq_zero] at h
    -- The inclusions of `V i ⊓ V j` in `V i` and `V j` are `homOfLE`.
    change (F ⊗ tensorPow L (N + M)).presheaf.map (homOfLE inf_le_left).op _ =
      (F ⊗ tensorPow L (N + M)).presheaf.map (homOfLE inf_le_right).op _
    simp only [z, map_tmulRight_tensorPowSection]
    rw [← hu (i, j), tmulRight_tensorPowSection_smul]
    congr 1
    simp only [y'', F.map_smul, map_pow]
    rw [← h, hfu (i, j), smul_smul, smul_smul]
    congr 1
    ring
  obtain ⟨g, hg, -⟩ := TopCat.Sheaf.existsUnique_gluing'
    (⟨(F ⊗ tensorPow L (N + M)).presheaf, (F ⊗ tensorPow L (N + M)).isSheaf⟩ :
      TopCat.Sheaf AddCommGrpCat X) V U (fun i ↦ homOfLE (hVU i)) hUV z hc
  -- On each `X_s ∩ V i`, both sections restrict to `t ⊗ s^(N + M)`.
  refine ⟨N + M, g, TopCat.Sheaf.eq_of_locally_eq'
    (⟨(F ⊗ tensorPow L (N + M)).presheaf, (F ⊗ tensorPow L (N + M)).isSheaf⟩ :
      TopCat.Sheaf AddCommGrpCat X) (fun i ↦ X.basicOpen (f i)) _ (fun i ↦ homOfLE (hfD i))
    (fun x hx ↦ ?_) _ _ fun i ↦ ?_⟩
  · obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hUV (L.nonvanishingLocus_le s hx))
    exact Opens.mem_iSup.mpr ⟨i, (hDf i).ge ⟨hi, hx⟩⟩
  -- The restriction maps of this sheaf are those of `F ⊗ L^(N + M)`.
  change (F ⊗ tensorPow L (N + M)).presheaf.map _ _ = (F ⊗ tensorPow L (N + M)).presheaf.map _ _
  have hg' := congrArg ((F ⊗ tensorPow L (N + M)).presheaf.map
    (homOfLE (X.basicOpen_le (f i))).op) (hg i)
  simp only [← Functor.map_comp_apply, ← op_comp, homOfLE_comp] at hg'
  rw [← Functor.map_comp_apply, ← op_comp, homOfLE_comp, hg', map_tmulRight_tensorPowSection,
    map_tmulRight_tensorPowSection]
  simp only [y'', F.map_smul, map_pow, hy', smul_smul, ← pow_add]
  rw [add_comm M N, ← tmulRight_tensorPowSection_smul, hs i]
  simp only [← Functor.map_comp_apply, ← op_comp, homOfLE_comp]

/-- **Sections over the nonvanishing locus extend after tensoring with every large power of the
section.** Let `F` be quasi-coherent and `L` invertible, and let `s` be a section of `L` over a
quasi-compact quasi-separated open `U`. For every section `t` of `F` over the nonvanishing locus
`X_s` and every sufficiently large `n`, there is a section of `F ⊗ Lⁿ` over `U` whose restriction
to `X_s` is `t ⊗ sⁿ`. -/
theorem eventually_exists_map_eq_tmulRight_tensorPowSection [F.IsQuasicoherent] {U : X.Opens}
    (hU : IsCompact (U : Set X)) (hU' : IsQuasiSeparated (U : Set X)) (s : Γ(L, U))
    (t : Γ(F, L.nonvanishingLocus s)) :
    ∀ᶠ n in Filter.atTop, ∃ t' : Γ(F ⊗ tensorPow L n, U),
      (F ⊗ tensorPow L n).presheaf.map (homOfLE (L.nonvanishingLocus_le s)).op t' =
        tmulRight F
          (tensorPowSection (L.presheaf.map (homOfLE (L.nonvanishingLocus_le s)).op s) n) t := by
  obtain ⟨N, t', ht'⟩ := exists_map_eq_tmulRight_tensorPowSection F hU hU' s t
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  -- Tensor the extension of `t ⊗ sᴺ` with `sᵐ`.
  refine ⟨tensorPowTransition F s N m t', ?_⟩
  rw [map_tensorPowTransition, ht', tensorPowTransition_tmulRight_tensorPowSection]

/-- **High twists detect vanishing over the nonvanishing locus.** Let `F` be quasi-coherent and `L`
invertible, let `s` be a section of `L` over a quasi-compact quasi-separated open `U`, and let
`φ : F ⟶ G` be a morphism to an arbitrary module. If `φ ⊗ Lⁿ` vanishes on the sections over `U` for
arbitrarily large `n`, then `φ` vanishes on the sections over the nonvanishing locus `X_s`. -/
theorem app_nonvanishingLocus_eq_zero_of_frequently_whiskerRight_tensorPow_app_eq_zero
    {F G : X.Modules} [F.IsQuasicoherent] (φ : F ⟶ G) {U : X.Opens} (hU : IsCompact (U : Set X))
    (hU' : IsQuasiSeparated (U : Set X)) (s : Γ(L, U))
    (h : ∃ᶠ n : ℕ in Filter.atTop, (φ ▷ tensorPow L n).app U = 0) :
    φ.app (L.nonvanishingLocus s) = 0 := by
  ext t
  obtain ⟨n, hn, t', ht'⟩ := (h.and_eventually
    (eventually_exists_map_eq_tmulRight_tensorPowSection F hU hU' s t)).exists
  refine (bijective_tmulRight_tensorPowSection_map_nonvanishingLocus G s n).injective ?_
  rw [← whiskerRight_app_tmulRight, ← ht', Hom.naturality_apply, hn]
  simp

/-- **Relations over the nonvanishing locus of the pull-back lift to a twist.** Let `g : Y ⟶ X` be a
morphism of schemes, `F` quasi-coherent and `L` invertible on `X`, let `s` be a section of `L` over
a quasi-compact quasi-separated open `U`, with nonvanishing locus `X_s`, and let `V ⊆ g⁻¹ U` be a
quasi-compact open. Let `x i` be finitely many sections of `F` over `X_s` and `a i` functions on
`V` such that `∑ i, a i • g^* (x i) = 0` over the nonvanishing locus of the pull-back of `s` to `V`.
Then for all large `n` there are sections `y i` of `F ⊗ Lⁿ` over `U` which restrict to `x i ⊗ sⁿ` on
`X_s` and satisfy `∑ i, a i • g^* (y i) = 0` over `V`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.eventually_exists_sum_smul_pullbackSectionsLE_eq_zero
    {Y : Scheme.{u}} (g : Y ⟶ X) (F : X.Modules) [F.IsQuasicoherent] {U : X.Opens}
    (hU : IsCompact (U : Set X)) (hU' : IsQuasiSeparated (U : Set X)) {V : Y.Opens}
    (hV : V ≤ g ⁻¹ᵁ U) (hVc : IsCompact (V : Set Y)) (s : Γ(L, U))
    {ι : Type*} [Fintype ι] (a : ι → Γ(Y, V)) (x : ι → Γ(F, L.nonvanishingLocus s))
    (h : ∑ i, Y.presheaf.map
        (homOfLE (nonvanishingLocus_le (g.pullbackSectionsLE L U V hV s))).op (a i) •
      g.pullbackSectionsLE F (L.nonvanishingLocus s) _
        (g.nonvanishingLocus_pullbackSectionsLE_le hV s) (x i) = 0) :
    ∀ᶠ n in Filter.atTop, ∃ y : ι → Γ(F ⊗ tensorPow L n, U),
      ∑ i, a i • g.pullbackSectionsLE (F ⊗ tensorPow L n) U V hV (y i) = 0 ∧
      ∀ i, (F ⊗ tensorPow L n).presheaf.map (homOfLE (L.nonvanishingLocus_le s)).op (y i) =
        tmulRight F
          (tensorPowSection (L.presheaf.map (homOfLE (L.nonvanishingLocus_le s)).op s) n)
          (x i) := by
  -- Every `x i ⊗ sᴺ` extends to `U` for some `N`.
  obtain ⟨N, hN⟩ := (Filter.eventually_all.mpr fun i ↦
    eventually_exists_map_eq_tmulRight_tensorPowSection F hU hU' s (x i)).exists
  choose y₀ hy₀ using hN
  let G := F ⊗ tensorPow L N
  let s' := g.pullbackSectionsLE L U V hV s
  let j := homOfLE (nonvanishingLocus_le s')
  -- The combination of the pull-backs of the extensions vanishes on the nonvanishing locus.
  have hT : ((pullback g).obj G).presheaf.map j.op
      (∑ i, a i • g.pullbackSectionsLE G U V hV (y₀ i)) = 0 := by
    apply (ConcreteCategory.bijective_of_isIso
      (((pullback g).mapTensorTensorPowIso F L N).hom.app _)).1
    rw [map_zero]
    refine (((pullback g).mapTensorTensorPowIso F L N).hom.naturality_apply j _).trans ?_
    simp only [map_sum, Hom.app_smul, Scheme.Modules.map_smul, j, s', G,
      g.map_mapTensorTensorPowIso_hom_app_pullbackSectionsLE F hV _ (nonvanishingLocus_le _)
        (g.nonvanishingLocus_pullbackSectionsLE_le hV s) (hy₀ _)]
    simp only [← LinearMap.map_smul, ← map_sum, h, map_zero]
  -- So it is killed by tensoring with the `m`-th power of the pull-back of `s`, for all large `m`.
  have : ((pullback g).obj G).IsQuasicoherent :=
    inferInstanceAs ((pullback g).obj (F ⊗ tensorPow L N)).IsQuasicoherent
  rw [← Filter.map_add_atTop_eq_nat N, Filter.eventually_map]
  refine (eventually_tmulRight_tensorPowSection_eq_zero (L := (pullback g).obj L)
    ((pullback g).obj G) hVc s' _ hT).mono fun m hm ↦ ?_
  refine ⟨fun i ↦ tensorPowTransition F s N m (y₀ i), ?_, fun i ↦ ?_⟩
  · let κ := ((pullback g).mapTensorTensorPowIso G L m).inv ≫
      (pullback g).map ((α_ F (tensorPow L N) _).hom ≫ F ◁ (tensorPowAddIso L N m).hom)
    have hκ (i : ι) : g.pullbackSectionsLE (F ⊗ tensorPow L (m + N)) U V hV
        (tensorPowTransition F s N m (y₀ i)) =
        κ.app V (tmulRight ((pullback g).obj G) (tensorPowSection s' m)
          (g.pullbackSectionsLE G U V hV (y₀ i))) := by
      rw [tensorPowTransition_apply, ← g.pullbackSectionsLE_naturality, Hom.comp_app,
        ConcreteCategory.comp_apply, g.mapTensorTensorPowIso_inv_app_tmulRight]
    simp only [hκ, ← Hom.app_smul, ← LinearMap.map_smul, ← map_sum]
    rw [hm, map_zero]
  · rw [map_tensorPowTransition, hy₀, tensorPowTransition_tmulRight_tensorPowSection]

/-- **Relations over the nonvanishing locus lift to relations among sections of a twist.** Let `F`
be quasi-coherent and `L` invertible, and let `s` be a section of `L` over a quasi-compact
quasi-separated open `U`, with nonvanishing locus `X_s`. Let `x i` be finitely many sections of `F`
over `X_s` and `f i` functions on `U` with `∑ i, f i • x i = 0` over `X_s`. Then for all large
`n` there are sections `y i` of `F ⊗ Lⁿ` over `U` which restrict to `x i ⊗ sⁿ` on `X_s` and
satisfy `∑ i, f i • y i = 0` over `U`. -/
theorem eventually_exists_sum_smul_eq_zero [F.IsQuasicoherent] {U : X.Opens}
    (hU : IsCompact (U : Set X)) (hU' : IsQuasiSeparated (U : Set X)) (s : Γ(L, U))
    {ι : Type*} [Fintype ι] (f : ι → Γ(X, U)) (x : ι → Γ(F, L.nonvanishingLocus s))
    (h : ∑ i, X.presheaf.map (homOfLE (L.nonvanishingLocus_le s)).op (f i) • x i = 0) :
    ∀ᶠ n in Filter.atTop, ∃ y : ι → Γ(F ⊗ tensorPow L n, U), ∑ i, f i • y i = 0 ∧
      ∀ i, (F ⊗ tensorPow L n).presheaf.map (homOfLE (L.nonvanishingLocus_le s)).op (y i) =
        tmulRight F
          (tensorPowSection (L.presheaf.map (homOfLE (L.nonvanishingLocus_le s)).op s) n)
          (x i) := by
  -- This is the case `g = 𝟙 X`, `V = U` of the lifting along a morphism.
  have hV : U ≤ 𝟙 X ⁻¹ᵁ U := (Scheme.Hom.id_preimage U).ge
  refine (Scheme.Hom.eventually_exists_sum_smul_pullbackSectionsLE_eq_zero (𝟙 X) F hU hU' hV hU s f
    x ?_).mono fun n ⟨y, hy, hyx⟩ ↦ ⟨y, ?_, hyx⟩
  · have hle := Scheme.Hom.nonvanishingLocus_pullbackSectionsLE_le (𝟙 X) hV s
    rw [Scheme.Hom.id_preimage] at hle
    simpa only [map_sum, map_smulₛₗ, map_zero, Scheme.Hom.id_appLE, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, ← op_comp, homOfLE_comp] using
      congrArg (Scheme.Hom.pullbackSectionsLE (𝟙 X) F _ _ hle) h
  · -- Pull-back of sections along the identity is injective.
    have : IsIso (homOfLE hV) := homOfLE_isIso_of_eq _ (Scheme.Hom.id_preimage U).symm
    apply Scheme.Hom.pullbackSectionsLE_injective_of_isIso (𝟙 X) _ U U hV
      (Function.LeftInverse.injective (Scheme.Hom.pullbackSections_id _ U))
    simpa only [map_sum, map_smulₛₗ, map_zero, Scheme.Hom.id_appLE X (le_refl U), homOfLE_refl,
      op_id, CategoryTheory.Functor.map_id, CommRingCat.hom_id, RingHom.id_apply] using hy

/-- **Twisting an extension once more by the section recovers the nonvanishing locus.** Let `F`
and `L` be invertible and `u` a section of `L` over `U`. If a section `g` of `F ⊗ Lᵐ` over `U`, with
`m > 0`, restricts on `X_u` to `t ⊗ uᵐ` for a section `t` of `F` over `X_u`, then `g ⊗ u` vanishes
nowhere exactly where `t` does. -/
theorem nonvanishingLocus_tmulRight_of_map_eq
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X F] {U : X.Opens} {m : ℕ} (hm : 0 < m)
    (u : Γ(L, U)) (t : Γ(F, L.nonvanishingLocus u)) (g : Γ(F ⊗ tensorPow L m, U))
    (hg : (F ⊗ tensorPow L m).presheaf.map (homOfLE (L.nonvanishingLocus_le u)).op g =
      tmulRight F (tensorPowSection (L.presheaf.map (homOfLE (L.nonvanishingLocus_le u)).op u) m)
        t) :
    ((F ⊗ tensorPow L m) ⊗ L).nonvanishingLocus (tmulRight _ u g) = F.nonvanishingLocus t := by
  rw [nonvanishingLocus_tmulRight, inf_comm,
    ← nonvanishingLocus_map (homOfLE (L.nonvanishingLocus_le u)), hg, nonvanishingLocus_tmulRight,
    nonvanishingLocus_tensorPowSection _ hm, nonvanishingLocus_map, inf_idem]
  exact inf_eq_left.mpr (F.nonvanishingLocus_le t)

/-- A regular function over the nonvanishing locus of a line-bundle section extends after
multiplication by every sufficiently large tensor power of that section. -/
theorem eventually_exists_map_eq_smul_tensorPowSection {U : X.Opens}
    (hU : IsCompact (U : Set X)) (hU' : IsQuasiSeparated (U : Set X)) (s : Γ(L, U))
    (t : Γ(X, L.nonvanishingLocus s)) :
    ∀ᶠ n in Filter.atTop, ∃ t' : Γ(tensorPow L n, U),
      (tensorPow L n).presheaf.map (homOfLE (L.nonvanishingLocus_le s)).op t' =
        t • tensorPowSection (L.presheaf.map (homOfLE (L.nonvanishingLocus_le s)).op s) n := by
  filter_upwards [eventually_exists_map_eq_tmulRight_tensorPowSection (𝟙_ X.Modules)
    hU hU' s t] with n hn
  obtain ⟨t', ht'⟩ := hn
  refine ⟨(λ_ (tensorPow L n)).hom.app U t', ?_⟩
  have hnat : (tensorPow L n).presheaf.map
      (homOfLE (L.nonvanishingLocus_le s)).op ((λ_ (tensorPow L n)).hom.app U t') =
      (λ_ (tensorPow L n)).hom.app _
        ((𝟙_ X.Modules ⊗ tensorPow L n).presheaf.map
          (homOfLE (L.nonvanishingLocus_le s)).op t') :=
    ((λ_ (tensorPow L n)).hom.mapPresheaf.naturality_apply _ t').symm
  rw [hnat, ht', leftUnitor_hom_app_tmulRight]

section Monomials

variable {U : X.Opens}

/-- The function `f` on the nonvanishing locus `U_s` of a section `s` of `L` over `U` extends
after multiplication by `sⁿ`: some section of `Lⁿ` over `U` restricts to `f • sⁿ` on `U_s`. -/
private def Extends (s : Γ(L, U)) (n : ℕ) (f : Γ(X, L.nonvanishingLocus s)) : Prop :=
  ∃ σ : Γ(tensorPow L n, U),
    (tensorPow L n).presheaf.map (homOfLE (L.nonvanishingLocus_le s)).op σ =
      f • tensorPowSection (L.presheaf.map (homOfLE (L.nonvanishingLocus_le s)).op s) n

private theorem extends_one (s : Γ(L, U)) (n : ℕ) : Extends s n 1 :=
  ⟨tensorPowSection s n, by rw [map_tensorPowSection, one_smul]⟩

private theorem Extends.mul {s : Γ(L, U)} {a b : ℕ} {f g : Γ(X, L.nonvanishingLocus s)}
    (hf : Extends s a f) (hg : Extends s b g) : Extends s (b + a) (f * g) := by
  obtain ⟨σ, hσ⟩ := hf
  obtain ⟨τ, hτ⟩ := hg
  exact ⟨mulTensorPowSections σ τ, by
    rw [map_mulTensorPowSections, hσ, hτ, mulTensorPowSections_smul_tensorPowSection]⟩

private theorem Extends.mono {s : Γ(L, U)} {a n : ℕ} {f : Γ(X, L.nonvanishingLocus s)}
    (hf : Extends s a f) (h : a ≤ n) : Extends s n f := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa only [one_mul] using (extends_one s c).mul hf

private theorem Extends.pow {s : Γ(L, U)} {a : ℕ} {f : Γ(X, L.nonvanishingLocus s)}
    (hf : Extends s a f) (m : ℕ) : Extends s (a * m) (f ^ m) := by
  induction m with
  | zero => simpa only [mul_zero, pow_zero] using extends_one s 0
  | succ m ih => simpa only [pow_succ, mul_add, mul_one, add_comm] using ih.mul hf

private theorem extends_prod {s : Γ(L, U)} {ι : Type*} (t : Finset ι) {a : ι → ℕ}
    {f : ι → Γ(X, L.nonvanishingLocus s)} (h : ∀ i ∈ t, Extends s (a i) (f i)) :
    Extends s (∑ i ∈ t, a i) (∏ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Finset.prod_empty] using extends_one s 0
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, add_comm]
    exact (h i (Finset.mem_insert_self i t)).mul
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- **Monomials extend after multiplication by a power of the section linear in their degree.**
Let `s` be a section of an invertible sheaf `L` over a quasi-compact quasi-separated open `U`, and
`x` a finite family of functions on the nonvanishing locus `U_s`. There is `e > 0` such that for
every multi-exponent `α` and every `n ≥ e ∑ᵢ αᵢ`, some section of `Lⁿ` over `U` restricts on `U_s`
to `(∏ᵢ xᵢ^{αᵢ}) • sⁿ`. -/
theorem exists_forall_exists_map_eq_prod_pow_smul_tensorPowSection (hU : IsCompact (U : Set X))
    (hU' : IsQuasiSeparated (U : Set X)) (s : Γ(L, U)) {ι : Type*} [Finite ι]
    (x : ι → Γ(X, L.nonvanishingLocus s)) :
    ∃ e : ℕ, 0 < e ∧ ∀ (α : ι →₀ ℕ) (n : ℕ), e * α.degree ≤ n →
      ∃ σ : Γ(tensorPow L n, U),
        (tensorPow L n).presheaf.map (homOfLE (L.nonvanishingLocus_le s)).op σ =
          (α.prod fun i m ↦ x i ^ m) •
            tensorPowSection (L.presheaf.map (homOfLE (L.nonvanishingLocus_le s)).op s) n := by
  -- Each `xᵢ` extends after multiplication by `sⁿ` for all large `n`, hence for a common `n`.
  have hext := Filter.eventually_all.mpr fun i ↦
    eventually_exists_map_eq_smul_tensorPowSection hU hU' s (x i)
  obtain ⟨e, he⟩ := Filter.eventually_atTop.mp hext
  refine ⟨e + 1, e.succ_pos, fun α n hn ↦ ?_⟩
  have hx (i : ι) : Extends s (e + 1) (x i) := he (e + 1) e.le_succ i
  refine Extends.mono (extends_prod α.support fun i _ ↦ (hx i).pow (α i)) ?_
  rwa [← Finset.mul_sum, ← Finsupp.degree_apply]

end Monomials

/-- **Serre's theorem on global generation of twists.** Let `X` be a quasi-compact scheme and
`L` an invertible sheaf on `X` such that `X` is covered by affine nonvanishing loci of global
sections of `L`; on a projective scheme over a ring, the sheaf `𝒪(1)` is the motivating example.
Then for every quasi-coherent `𝒪_X`-module `F` of finite type and every sufficiently large `n`, the
twist `F ⊗ Lⁿ` is generated by finitely many global sections. -/
theorem eventually_exists_generatingSections_tensor_tensorPow [CompactSpace X]
    [F.IsQuasicoherent] [F.IsFiniteType]
    (hL : ∀ x : X, ∃ s : Γ(L, ⊤), x ∈ L.nonvanishingLocus s ∧
      IsAffineOpen (L.nonvanishingLocus s)) :
    ∀ᶠ n in Filter.atTop, ∃ σ : (F ⊗ tensorPow L n).GeneratingSections, σ.IsFiniteType := by
  have := quasiSeparatedSpace_of_forall_isAffineOpen_nonvanishingLocus hL
  have : L.IsQuasicoherent :=
    TauCeti.AlgebraicGeometry.InvertibleSheaf.isQuasicoherent_obj ⟨L, ‹_›⟩
  -- Finitely many affine nonvanishing loci `V i = X_{s i}` cover `X`.
  choose s hxs hs using hL
  obtain ⟨T, hcov⟩ := L.exists_finset_iSup_nonvanishingLocus_eq_top s hxs
  let V (i : T) : X.Opens := L.nonvanishingLocus (s i)
  -- Over each `V i`, the sections of `F` are generated by a finite set `G i`.
  choose G hG using fun i : T ↦ (F.finite_sections_of_isAffineOpen (V i) (hs i)).fg_top
  -- For every large `n`, each `g ∈ G i` gives a global section of `F ⊗ Lⁿ` restricting to
  -- `g ⊗ (s i)ⁿ` on `V i`.
  have hext := Filter.eventually_all.mpr fun p : Σ i : T, G i ↦
    eventually_exists_map_eq_tmulRight_tensorPowSection F (U := ⊤)
      (by simpa using isCompact_univ) (by simpa using isQuasiSeparated_univ) (s p.fst) p.snd.val
  filter_upwards [hext] with n hn
  choose t' ht' using hn
  -- On `V i`, tensoring with `(s i)ⁿ` is a linear bijection, which carries the generators `G i`
  -- of `Γ(V i, F)` to restrictions of the sections `t'`.
  have hspan (i : T) : Submodule.span Γ(X, V i) (Set.range fun p ↦
      (F ⊗ tensorPow L n).presheaf.map (homOfLE le_top : V i ⟶ ⊤).op (t' p)) = ⊤ := by
    have hbij := F.bijective_tmulRight_tensorPowSection_map_nonvanishingLocus (s i) n
    rw [eq_top_iff, ← LinearMap.range_eq_top.mpr hbij.surjective, ← Submodule.map_top, ← hG i,
      Submodule.map_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨⟨i, g, hg⟩, ht' ⟨i, g, hg⟩⟩
  exact ⟨⟨Σ i : T, G i, fun p ↦ (F ⊗ tensorPow L n).sectionsEquivTop.symm (t' p),
    epi_freeHomEquiv_symm_of_span_eq_top _ t' (fun i : T ↦ hs i) hcov hspan⟩, ⟨inferInstance⟩⟩

end

end AlgebraicGeometry.Scheme.Modules
