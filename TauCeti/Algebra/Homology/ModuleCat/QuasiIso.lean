/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.Algebra.Homology.GradedCochainComplex
import TauCeti.Algebra.Module.GradedModule.Internal

/-!
# Quasi-isomorphisms of complexes of modules, on elements

A chain map `φ : K ⟶ L` of complexes of modules is a quasi-isomorphism in degree `n` exactly when
every degree-`n` cycle of `L` is the image of a cycle of `K` up to a boundary, and every degree-`n`
cycle of `K` whose image is a boundary is itself a boundary
(`HomologicalComplex.moduleCat_quasiIsoAt_iff`, and `CochainComplex.moduleCat_quasiIsoAt_iff` for
cochain complexes indexed by `ℤ`). These are surjectivity and injectivity of the
induced map on homology, written on representatives; the first condition alone is surjectivity
(`HomologicalComplex.moduleCat_epi_homologyMap_iff`). Read through these conditions, homology
commutes with directed unions: a chain map which restricts to quasi-isomorphisms on the stages of a
directed exhaustion of its source and target by subcomplexes is a quasi-isomorphism
(`HomologicalComplex.moduleCat_quasiIso_of_forall_exists`). For chain complexes indexed by `ℤ`,
the two conditions in all degrees combine into one: every relative cycle `(x, y)`, with `d x = 0`
and `φ x = d y`, is a relative boundary `(d u, φ u + d v)` (`ChainComplex.moduleCat_quasiIso_iff`).

For the cochain complexes `TauCeti.gradedCochainComplex` assembled from graded modules, the two
conditions in all degrees combine into one statement about homogeneous elements
(`TauCeti.quasiIso_gradedCochainComplexHom_iff`): every relative cycle `(x, y)`, with `dM x = 0`
and `f x = dN y`, is a relative boundary `(dM u, f u + dN v)`. This is the acyclicity of the
mapping cone of `f`, written without constructing the cone, and it is the form in which a
quasi-isomorphism can be propagated along a filtration one generator degree at a time. When the
gradings come with decompositions, the same condition may be asked of all elements rather than
homogeneous ones (`TauCeti.quasiIso_gradedCochainComplexHom_iff_forall_exists`).

## Main results

* `HomologicalComplex.moduleCat_epi_homologyMap_iff`: surjectivity on homology in one degree, on
  elements.
* `HomologicalComplex.moduleCat_quasiIsoAt_iff`: quasi-isomorphisms in one degree, on elements.
* `CochainComplex.moduleCat_quasiIsoAt_iff`: the same for cochain complexes indexed by `ℤ`, with
  neighbouring degrees `n - 1` and `n + 1`.
* `HomologicalComplex.moduleCat_exists_d_eq_of_quasiIsoAt`: relative cycles of a quasi-isomorphism
  are relative boundaries, for any complex shape.
* `ChainComplex.moduleCat_quasiIso_iff`: quasi-isomorphisms of chain complexes indexed by `ℤ` are
  the maps whose relative cycles are relative boundaries.
* `ChainComplex.quasiIsoAt_of_surjective_of_injective`: a chain map of complexes indexed by `ℕ`
  that is bijective in degree `q`, surjective in degree `q + 1` and injective in degree `q - 1` is
  a quasi-isomorphism in degree `q`.
* `ChainComplex.finrank_homology_eq_of_surjective_of_injective`: such a chain map keeps the rank
  of the homology in degree `q`.
* `HomologicalComplex.moduleCat_quasiIso_of_forall_exists`: a chain map that restricts to
  quasi-isomorphisms on a directed exhaustion of its source and target by subcomplexes is a
  quasi-isomorphism.
* `TauCeti.quasiIso_gradedCochainComplexHom_iff`: quasi-isomorphisms of graded cochain complexes
  are the maps whose relative cycles are relative boundaries.
* `TauCeti.quasiIso_gradedCochainComplexHom_iff_forall_exists`: the same on all elements, for
  gradings with decompositions.
-/

public section

open CategoryTheory

namespace HomologicalComplex

variable {R : Type*} [Ring R] {ι : Type*} {c : ComplexShape ι}
  {K L : HomologicalComplex (ModuleCat R) c}

/-- **Surjectivity on homology for complexes of modules, on elements.** A chain map `φ` of
complexes of modules induces an epimorphism on degree-`n` homology exactly when every degree-`n`
cycle `y` of `L` is `φ x + d b` for a cycle `x` of `K`. Here `p = c.prev n` and `m = c.next n`. -/
theorem moduleCat_epi_homologyMap_iff (φ : K ⟶ L) {n p m : ι} (hp : c.prev n = p)
    (hm : c.next n = m) :
    Epi (homologyMap φ n) ↔
      ∀ y : L.X n, L.d n m y = 0 →
        ∃ x : K.X n, K.d n m x = 0 ∧ ∃ b : L.X p, L.d p n b = y - φ.f n x := by
  have hmap (x : K.X n) (hx : K.d n m x = 0) :
      homologyMap φ n (K.homologyπ n (K.moduleCatCyclesMk x m hm hx)) =
        L.homologyπ n (L.moduleCatCyclesMk (φ.f n x) m hm
          (by rw [Hom.comm_apply, hx, map_zero])) :=
    homologyMap_homologyπ_moduleCatCyclesMk φ x m hm hx
  rw [ModuleCat.epi_iff_surjective]
  constructor
  · intro hsurj y hy
    obtain ⟨z, hz⟩ := hsurj (L.homologyπ n (L.moduleCatCyclesMk y m hm hy))
    obtain ⟨x, hx, rfl⟩ := K.exists_homologyπ_moduleCatCyclesMk_eq m hm z
    have hyx : L.d n m (y - φ.f n x) = 0 := by
      rw [map_sub, hy, Hom.comm_apply, hx, map_zero, sub_zero]
    refine ⟨x, hx, ?_⟩
    -- The cycle `y - φ x` has zero homology class, so it is a boundary.
    have hsub : L.moduleCatCyclesMk (y - φ.f n x) m hm hyx =
        L.moduleCatCyclesMk y m hm hy - L.moduleCatCyclesMk (φ.f n x) m hm
          (by rw [Hom.comm_apply, hx, map_zero]) :=
      L.moduleCat_iCycles_injective n (by simp only [map_sub, iCycles_moduleCatCyclesMk])
    obtain ⟨b, hb⟩ := (L.moduleCat_homologyπ_eq_zero_iff hp
      (L.moduleCatCyclesMk (y - φ.f n x) m hm hyx)).1
      (by rw [hsub, map_sub, ← hmap x hx, hz, sub_self])
    refine ⟨b, ?_⟩
    rw [← moduleCat_iCycles_toCycles_apply, hb, iCycles_moduleCatCyclesMk]
  · intro hsurj z
    obtain ⟨y, hy, rfl⟩ := L.exists_homologyπ_moduleCatCyclesMk_eq m hm z
    obtain ⟨x, hx, b, hb⟩ := hsurj y hy
    refine ⟨K.homologyπ n (K.moduleCatCyclesMk x m hm hx), ?_⟩
    rw [hmap]
    exact L.moduleCat_homologyπ_eq_of_iCycles_sub_eq_d (-b) (by
      rw [iCycles_moduleCatCyclesMk, iCycles_moduleCatCyclesMk, map_neg, hb, neg_sub])

/-- **Quasi-isomorphisms of complexes of modules, on elements.** A chain map `φ` of complexes of
modules is a quasi-isomorphism in degree `n` exactly when every degree-`n` cycle `y` of `L` is
`φ x + d b` for a cycle `x` of `K`, and every degree-`n` cycle `x` of `K` whose image `φ x` is a
boundary is itself a boundary. Here `p = c.prev n` and `m = c.next n`. -/
theorem moduleCat_quasiIsoAt_iff (φ : K ⟶ L) {n p m : ι} (hp : c.prev n = p)
    (hm : c.next n = m) :
    QuasiIsoAt φ n ↔
      (∀ y : L.X n, L.d n m y = 0 →
        ∃ x : K.X n, K.d n m x = 0 ∧ ∃ b : L.X p, L.d p n b = y - φ.f n x) ∧
      (∀ x : K.X n, K.d n m x = 0 → ∀ b : L.X p, L.d p n b = φ.f n x →
        ∃ a : K.X p, K.d p n a = x) := by
  -- A cycle has zero homology class exactly when it is a boundary, on underlying elements.
  have hzero {M : HomologicalComplex (ModuleCat R) c} (x : M.X n) (hx : M.d n m x = 0) :
      M.homologyπ n (M.moduleCatCyclesMk x m hm hx) = 0 ↔ ∃ b : M.X p, M.d p n b = x := by
    rw [M.moduleCat_homologyπ_eq_zero_iff hp]
    refine exists_congr fun b ↦ ?_
    rw [← (M.moduleCat_iCycles_injective n).eq_iff, iCycles_moduleCatCyclesMk,
      moduleCat_iCycles_toCycles_apply]
  have hmap (x : K.X n) (hx : K.d n m x = 0) :
      homologyMap φ n (K.homologyπ n (K.moduleCatCyclesMk x m hm hx)) =
        L.homologyπ n (L.moduleCatCyclesMk (φ.f n x) m hm
          (by rw [Hom.comm_apply, hx, map_zero])) :=
    homologyMap_homologyπ_moduleCatCyclesMk φ x m hm hx
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective,
    ← moduleCat_epi_homologyMap_iff φ hp hm, ModuleCat.epi_iff_surjective]
  refine and_comm.trans (and_congr Iff.rfl ⟨fun hinj x hx b hb ↦ ?_, fun hinj ↦ ?_⟩)
  · exact (hzero x hx).1 (hinj ((hmap x hx).trans
      (((hzero _ _).2 ⟨b, hb⟩).trans (map_zero _).symm)))
  · refine (injective_iff_map_eq_zero (homologyMap φ n).hom).2 fun z hz ↦ ?_
    obtain ⟨x, hx, rfl⟩ := K.exists_homologyπ_moduleCatCyclesMk_eq m hm z
    have hz' : homologyMap φ n (K.homologyπ n (K.moduleCatCyclesMk x m hm hx)) = 0 := hz
    rw [hmap, hzero] at hz'
    obtain ⟨b, hb⟩ := hz'
    exact (hzero x hx).2 (hinj x hx b hb)

/-- **Relative cycles of a quasi-isomorphism are relative boundaries.** Let `φ : K ⟶ L` be a chain
map of complexes of modules which is a quasi-isomorphism in degrees `i` and `j`, for consecutive
degrees `i ⟶ j`. If `x : K.X j` and `y : L.X i` satisfy `d x = 0` and `d y = φ x`, then there are
`u : K.X i` and `v : L.X h`, for `h = c.prev i`, with `d u = x` and `φ u + d v = y`. -/
theorem moduleCat_exists_d_eq_of_quasiIsoAt (φ : K ⟶ L) {h i j k : ι} (hh : c.prev i = h)
    (hij : c.Rel i j) (hk : c.next j = k) [QuasiIsoAt φ i] [QuasiIsoAt φ j] {x : K.X j}
    (hx : K.d j k x = 0) {y : L.X i} (hy : L.d i j y = φ.f j x) :
    ∃ u : K.X i, K.d i j u = x ∧ ∃ v : L.X h, φ.f i u + L.d h i v = y := by
  -- `x` is a cycle whose image is a boundary, hence a boundary `d a`; then `y - φ a` is a cycle,
  -- hence `φ c + d v` for a cycle `c`, and `u = a + c` works.
  obtain ⟨a, ha⟩ := ((moduleCat_quasiIsoAt_iff φ (c.prev_eq' hij) hk).1 inferInstance).2 x hx y hy
  have hcyc : L.d i j (y - φ.f i a) = 0 := by
    rw [map_sub, hy, Hom.comm_apply, ha, sub_self]
  obtain ⟨c, hc, v, hv⟩ :=
    ((moduleCat_quasiIsoAt_iff φ hh (c.next_eq' hij)).1 inferInstance).1 _ hcyc
  refine ⟨a + c, by rw [map_add, ha, hc, add_zero], v, ?_⟩
  rw [hv, map_add]
  abel

/-- **Quasi-isomorphisms pass to exhaustive unions, on elements.** Let `φ : K ⟶ L` be a chain map
of complexes of modules, and let `φ' i : K' i ⟶ L' i` be quasi-isomorphisms with degreewise
injective chain maps `a i : K' i ⟶ K` and `b i : L' i ⟶ L` intertwining `φ' i` with `φ`. If every
element of `K` and every element of `L` lie in the images of `a i` and `b i` for a common index
`i`, as for the inclusions of a directed family of subcomplexes exhausting `K` and `L`, then `φ`
is a quasi-isomorphism.

This is the commutation of homology with such directed unions, stated on elements. -/
theorem moduleCat_quasiIso_of_forall_exists {ι' : Type*} (φ : K ⟶ L)
    {K' L' : ι' → HomologicalComplex (ModuleCat R) c} (φ' : ∀ i, K' i ⟶ L' i)
    (hφ' : ∀ i, QuasiIso (φ' i)) (a : ∀ i, K' i ⟶ K) (b : ∀ i, L' i ⟶ L)
    (hab : ∀ i, φ' i ≫ b i = a i ≫ φ) (ha : ∀ i n, Function.Injective ((a i).f n))
    (hb : ∀ i n, Function.Injective ((b i).f n))
    (hex : ∀ n p (x : K.X n) (y : L.X p),
      ∃ i, (∃ x', (a i).f n x' = x) ∧ ∃ y', (b i).f p y' = y) :
    QuasiIso φ := by
  -- `φ' i` followed by `b i` is `a i` followed by `φ`, on elements.
  have hab' (i : ι') (n : ι) (x' : (K' i).X n) : (b i).f n ((φ' i).f n x') = φ.f n ((a i).f n x') :=
    by rw [← ModuleCat.comp_apply, ← comp_f, hab, comp_f, ModuleCat.comp_apply]
  rw [quasiIso_iff]
  intro n
  refine (moduleCat_quasiIsoAt_iff φ rfl rfl).2 ⟨fun y hy ↦ ?_, fun x hx z hz ↦ ?_⟩
  · -- A cycle `y` of `L` comes from a cycle `y'` of some `L' i`, which `φ' i` hits up to a
    -- boundary.
    obtain ⟨i, -, y', rfl⟩ := hex n n 0 y
    have hy' : (L' i).d n (c.next n) y' = 0 :=
      hb i _ (by rw [← Hom.comm_apply, hy, map_zero])
    obtain ⟨x', hx', w', hw'⟩ :=
      ((moduleCat_quasiIsoAt_iff (φ' i) rfl rfl).1 ((hφ' i).quasiIsoAt n)).1 y' hy'
    refine ⟨(a i).f n x', by rw [Hom.comm_apply, hx', map_zero], (b i).f _ w', ?_⟩
    rw [Hom.comm_apply, hw', map_sub, hab']
  · -- A cycle `x` of `K` with `φ x = d z`: see `x` and `z` at a common stage `i`, where the cycle
    -- `x'` over `x` has image `d z'`, so it bounds there.
    obtain ⟨i, ⟨x', rfl⟩, z', rfl⟩ := hex n _ x z
    have hx' : (K' i).d n (c.next n) x' = 0 :=
      ha i _ (by rw [← Hom.comm_apply, hx, map_zero])
    have hz' : (L' i).d (c.prev n) n z' = (φ' i).f n x' :=
      hb i n (by rw [← Hom.comm_apply, hz, hab'])
    obtain ⟨u', hu'⟩ :=
      ((moduleCat_quasiIsoAt_iff (φ' i) rfl rfl).1 ((hφ' i).quasiIsoAt n)).2 x' hx' z' hz'
    exact ⟨(a i).f _ u', by rw [Hom.comm_apply, hu']⟩

end HomologicalComplex

namespace CochainComplex

variable {R : Type*} [Ring R]

/-- `HomologicalComplex.moduleCat_quasiIsoAt_iff` for cochain complexes indexed by `ℤ`, where the
neighbouring degrees of `n` are `n - 1` and `n + 1`. -/
theorem moduleCat_quasiIsoAt_iff {K L : CochainComplex (ModuleCat R) ℤ} (φ : K ⟶ L) (n : ℤ) :
    QuasiIsoAt φ n ↔
      (∀ y : L.X n, L.d n (n + 1) y = 0 →
        ∃ x : K.X n, K.d n (n + 1) x = 0 ∧ ∃ b : L.X (n - 1), L.d (n - 1) n b = y - φ.f n x) ∧
      (∀ x : K.X n, K.d n (n + 1) x = 0 → ∀ b : L.X (n - 1), L.d (n - 1) n b = φ.f n x →
        ∃ a : K.X (n - 1), K.d (n - 1) n a = x) :=
  HomologicalComplex.moduleCat_quasiIsoAt_iff φ (CochainComplex.prev ℤ n) (CochainComplex.next ℤ n)

end CochainComplex

namespace ChainComplex

variable {R : Type*} [Ring R]

/-- **Quasi-isomorphisms of `ℤ`-indexed chain complexes of modules, on relative cycles.** A chain
map `φ : K ⟶ L` is a quasi-isomorphism exactly when every relative cycle is a relative boundary:
for degrees with `h = i + 1`, `i = j + 1` and `j = k + 1`, whenever `x : K.X j` and `y : L.X i`
satisfy `d x = 0` and `d y = φ x`, there are `u : K.X i` and `v : L.X h` with `d u = x` and
`φ u + d v = y`. This is the acyclicity of the mapping cone of `φ`, written without constructing
the cone. The degrees are arbitrary integers subject to the three equations, so the criterion
applies to complexes whose terms are indexed by expressions in the degree. -/
theorem moduleCat_quasiIso_iff {K L : ChainComplex (ModuleCat R) ℤ} (φ : K ⟶ L) :
    QuasiIso φ ↔ ∀ h i j k : ℤ, h = i + 1 → i = j + 1 → j = k + 1 →
      ∀ x : K.X j, K.d j k x = 0 → ∀ y : L.X i, L.d i j y = φ.f j x →
        ∃ u : K.X i, K.d i j u = x ∧ ∃ v : L.X h, φ.f i u + L.d h i v = y := by
  rw [quasiIso_iff]
  constructor
  · intro hq h i j k hh hi hj x hx y hy
    exact HomologicalComplex.moduleCat_exists_d_eq_of_quasiIsoAt φ
      ((ComplexShape.down ℤ).prev_eq' hh.symm) hi.symm ((ComplexShape.down ℤ).next_eq' hj.symm)
      hx hy
  · intro H n
    refine (HomologicalComplex.moduleCat_quasiIsoAt_iff φ (ChainComplex.prev ℤ n)
      (ChainComplex.next ℤ n)).2 ⟨fun y hy ↦ ?_, fun x hx b hb ↦ ?_⟩
    · -- A cycle `y`: the relative cycle `(0, y)` is a relative boundary.
      obtain ⟨u, hu, v, hv⟩ := H (n + 1) n (n - 1) (n - 1 - 1) rfl (by omega) (by omega) 0
        (map_zero _) y (by rw [hy, map_zero])
      exact ⟨u, hu, v, by rw [← hv, add_sub_cancel_left]⟩
    · -- A cycle `x` with `φ x = d b`: the relative cycle `(x, b)` is a relative boundary.
      obtain ⟨u, hu, -⟩ := H (n + 1 + 1) (n + 1) n (n - 1) rfl rfl (by omega) x hx b hb
      exact ⟨u, hu⟩

/-- A chain map of complexes of modules that is bijective in degree `q`, surjective in degree
`q + 1` and injective in degree `q - 1` is a quasi-isomorphism in degree `q`. This is
`HomologicalComplex.quasiIsoAt_of_epi_of_isIso_of_mono` for complexes of modules indexed by `ℕ`,
where the degrees around `q` are `q + 1` and `q - 1`. -/
theorem quasiIsoAt_of_surjective_of_injective {K L : ChainComplex (ModuleCat R) ℕ} (f : K ⟶ L)
    {q : ℕ} (hsurj₁ : Function.Surjective (f.f (q + 1)).hom)
    (hsurj : Function.Surjective (f.f q).hom) (hinj : Function.Injective (f.f q).hom)
    (hinj₁ : Function.Injective (f.f (q - 1)).hom) : QuasiIsoAt f q := by
  have hk : (ComplexShape.down ℕ).next q = q - 1 := by
    cases q with
    | zero => exact ChainComplex.next_nat_zero
    | succ n => exact ChainComplex.next_nat_succ n
  have : Epi (f.f ((ComplexShape.down ℕ).prev q)) := by
    rw [ChainComplex.prev ℕ q]
    exact (ModuleCat.epi_iff_surjective _).2 hsurj₁
  have : IsIso (f.f q) := (ConcreteCategory.isIso_iff_bijective _).2 ⟨hinj, hsurj⟩
  have : Mono (f.f ((ComplexShape.down ℕ).next q)) := by
    rw [hk]
    exact (ModuleCat.mono_iff_injective _).2 hinj₁
  exact HomologicalComplex.quasiIsoAt_of_epi_of_isIso_of_mono f q

/-- A chain map of complexes of modules that is bijective in degree `q`, surjective in degree
`q + 1` and injective in degree `q - 1` keeps the rank of the homology in degree `q`. -/
theorem finrank_homology_eq_of_surjective_of_injective {K L : ChainComplex (ModuleCat R) ℕ}
    (f : K ⟶ L) {q : ℕ} (hsurj₁ : Function.Surjective (f.f (q + 1)).hom)
    (hsurj : Function.Surjective (f.f q).hom) (hinj : Function.Injective (f.f q).hom)
    (hinj₁ : Function.Injective (f.f (q - 1)).hom) :
    Module.finrank R (L.homology q) = Module.finrank R (K.homology q) := by
  have := quasiIsoAt_of_surjective_of_injective f hsurj₁ hsurj hinj hinj₁
  exact (isoOfQuasiIsoAt f q).toLinearEquiv.finrank_eq.symm

end ChainComplex

namespace TauCeti

universe uR uM

variable {R : Type uR} {M N : Type uM} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]
  {ℳ : ℤ → Submodule R M} {dM : M →ₗ[R] M}
  {hdeg : LinearMap.IsHomogeneous dM ℳ ℳ 1} {hsq : ∀ p (x : ℳ p), dM (dM x) = 0}
  {𝒩 : ℤ → Submodule R N} {dN : N →ₗ[R] N}
  {hdegN : LinearMap.IsHomogeneous dN 𝒩 𝒩 1} {hsqN : ∀ p (x : 𝒩 p), dN (dN x) = 0}

/-- The forward direction of `TauCeti.quasiIso_gradedCochainComplexHom_iff`: a quasi-isomorphism
makes every relative cycle a relative boundary. -/
private theorem exists_relative_boundary_of_quasiIso_gradedCochainComplexHom (f : M →ₗ[R] N)
    (hf : LinearMap.IsHomogeneous f ℳ 𝒩 0) (hcomm : ∀ p (x : ℳ p), dN (f x) = f (dM x))
    (hq : QuasiIso (gradedCochainComplexHom (hdeg := hdeg) (hsq := hsq) (hdegN := hdegN)
      (hsqN := hsqN) f hf hcomm)) :
    ∀ n (x : M) (y : N), x ∈ ℳ (n + 1) → y ∈ 𝒩 n → dM x = 0 → f x = dN y →
      ∃ u ∈ ℳ n, ∃ v ∈ 𝒩 (n - 1), dM u = x ∧ f u + dN v = y := by
  rw [_root_.quasiIso_iff] at hq
  intro n x y hx hy hdx hfx
  -- `x` is a cycle whose image is a boundary, hence a boundary `dM u₀`.
  obtain ⟨a, ha⟩ := ((CochainComplex.moduleCat_quasiIsoAt_iff _ (n + 1)).1 (hq (n + 1))).2
    ((gradedCochainComplexXEquiv (n + 1)).symm ⟨x, hx⟩)
    ((gradedCochainComplex_d_eq_zero_iff rfl _).2 (by simpa only [LinearEquiv.apply_symm_apply]
      using hdx))
    ((gradedCochainComplexXEquiv (n + 1 - 1)).symm ⟨y, by rwa [add_sub_cancel_right]⟩)
    ((gradedCochainComplex_d_eq_iff (sub_add_cancel (n + 1) 1) _ _).2 (by
      simpa only [gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply,
        LinearEquiv.apply_symm_apply] using hfx.symm))
  set u₀ : M := (gradedCochainComplexXEquiv (n + 1 - 1) a : M)
  have hu₀ : u₀ ∈ ℳ n := by
    simpa only [add_sub_cancel_right] using (gradedCochainComplexXEquiv (n + 1 - 1) a).property
  have hdu₀ : dM u₀ = x := by
    simpa only [LinearEquiv.apply_symm_apply] using
      (gradedCochainComplex_d_eq_iff (sub_add_cancel (n + 1) 1) _ _).1 ha
  -- `y - f u₀` is a cycle, hence `f c + dN v` for a cycle `c`.
  have hyu : y - f u₀ ∈ 𝒩 n := (𝒩 n).sub_mem hy (by simpa using hf.map_mem hu₀)
  have hfd : dN (f u₀) = f (dM u₀) := hcomm n ⟨u₀, hu₀⟩
  have hcyc : dN (y - f u₀) = 0 := by rw [map_sub, hfd, hdu₀, hfx, sub_self]
  obtain ⟨c, hc, b, hb⟩ := ((CochainComplex.moduleCat_quasiIsoAt_iff _ n).1 (hq n)).1
    ((gradedCochainComplexXEquiv n).symm ⟨y - f u₀, hyu⟩)
    ((gradedCochainComplex_d_eq_zero_iff rfl _).2 (by simpa only [LinearEquiv.apply_symm_apply]
      using hcyc))
  have hdc : dM (gradedCochainComplexXEquiv n c) = 0 :=
    (gradedCochainComplex_d_eq_zero_iff rfl _).1 hc
  have hdb : dN (gradedCochainComplexXEquiv (n - 1) b) =
      y - f u₀ - f (gradedCochainComplexXEquiv n c) := by
    simpa only [map_sub, Submodule.coe_sub,
      gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply,
      LinearEquiv.apply_symm_apply] using
      (gradedCochainComplex_d_eq_iff (sub_add_cancel n 1) _ _).1 hb
  refine ⟨u₀ + gradedCochainComplexXEquiv n c, (ℳ n).add_mem hu₀ (SetLike.coe_mem _),
    gradedCochainComplexXEquiv (n - 1) b, SetLike.coe_mem _, ?_, ?_⟩
  · rw [map_add, hdu₀, hdc, add_zero]
  · rw [map_add, hdb]
    abel

/-- The reverse direction of `TauCeti.quasiIso_gradedCochainComplexHom_iff`: if every relative
cycle is a relative boundary, the induced cochain map is a quasi-isomorphism. -/
private theorem quasiIso_gradedCochainComplexHom_of_exists_relative_boundary (f : M →ₗ[R] N)
    (hf : LinearMap.IsHomogeneous f ℳ 𝒩 0) (hcomm : ∀ p (x : ℳ p), dN (f x) = f (dM x))
    (H : ∀ n (x : M) (y : N), x ∈ ℳ (n + 1) → y ∈ 𝒩 n → dM x = 0 → f x = dN y →
      ∃ u ∈ ℳ n, ∃ v ∈ 𝒩 (n - 1), dM u = x ∧ f u + dN v = y) :
    QuasiIso (gradedCochainComplexHom (hdeg := hdeg) (hsq := hsq) (hdegN := hdegN)
      (hsqN := hsqN) f hf hcomm) := by
  rw [_root_.quasiIso_iff]
  intro n
  refine (CochainComplex.moduleCat_quasiIsoAt_iff _ n).2 ⟨fun y hy ↦ ?_, fun x hx b hb ↦ ?_⟩
  · -- A cycle `y`: the relative cycle `(0, y)` is a relative boundary `(dM u, f u + dN v)`.
    have hdy : dN (gradedCochainComplexXEquiv n y) = 0 :=
      (gradedCochainComplex_d_eq_zero_iff rfl _).1 hy
    obtain ⟨u, hu, v, hv, hdu, huv⟩ := H n 0 (gradedCochainComplexXEquiv n y)
      (zero_mem _) (SetLike.coe_mem _) (map_zero dM) (by rw [map_zero, hdy])
    refine ⟨(gradedCochainComplexXEquiv n).symm ⟨u, hu⟩,
      (gradedCochainComplex_d_eq_zero_iff rfl _).2 (by simpa only [LinearEquiv.apply_symm_apply]
        using hdu),
      (gradedCochainComplexXEquiv (n - 1)).symm ⟨v, hv⟩,
      (gradedCochainComplex_d_eq_iff (sub_add_cancel n 1) _ _).2 ?_⟩
    simp only [map_sub, Submodule.coe_sub,
      gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply,
      LinearEquiv.apply_symm_apply, ← huv, add_sub_cancel_left]
  · -- A cycle `x` with `φ x = d b`: the relative cycle `(x, b)` is a relative boundary.
    have hx' : (gradedCochainComplexXEquiv n x : M) ∈ ℳ (n - 1 + 1) := by
      simpa only [sub_add_cancel] using SetLike.coe_mem (gradedCochainComplexXEquiv n x)
    have hdx : dM (gradedCochainComplexXEquiv n x) = 0 :=
      (gradedCochainComplex_d_eq_zero_iff rfl _).1 hx
    have hfx :
        f (gradedCochainComplexXEquiv n x) = dN (gradedCochainComplexXEquiv (n - 1) b) := by
      simpa only [gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply] using
        ((gradedCochainComplex_d_eq_iff (sub_add_cancel n 1) _ _).1 hb).symm
    obtain ⟨u, hu, v, -, hdu, -⟩ := H (n - 1) _ _ hx' (SetLike.coe_mem _) hdx hfx
    exact ⟨(gradedCochainComplexXEquiv (n - 1)).symm ⟨u, hu⟩,
      (gradedCochainComplex_d_eq_iff (sub_add_cancel n 1) _ _).2 (by
        simpa only [LinearEquiv.apply_symm_apply] using hdu)⟩

/-- **Quasi-isomorphisms of graded cochain complexes, on homogeneous elements.** The cochain map
induced by a degree-preserving map `f` commuting with the differentials is a quasi-isomorphism
exactly when every relative cycle is a relative boundary: whenever `x ∈ ℳ (n + 1)` and
`y ∈ 𝒩 n` satisfy `dM x = 0` and `f x = dN y`, there are `u ∈ ℳ n` and `v ∈ 𝒩 (n - 1)` with
`dM u = x` and `f u + dN v = y`. This is the acyclicity of the mapping cone of `f`. -/
theorem quasiIso_gradedCochainComplexHom_iff (f : M →ₗ[R] N)
    (hf : LinearMap.IsHomogeneous f ℳ 𝒩 0) (hcomm : ∀ p (x : ℳ p), dN (f x) = f (dM x)) :
    QuasiIso (gradedCochainComplexHom (hdeg := hdeg) (hsq := hsq) (hdegN := hdegN)
        (hsqN := hsqN) f hf hcomm) ↔
      ∀ n (x : M) (y : N), x ∈ ℳ (n + 1) → y ∈ 𝒩 n → dM x = 0 → f x = dN y →
        ∃ u ∈ ℳ n, ∃ v ∈ 𝒩 (n - 1), dM u = x ∧ f u + dN v = y := by
  exact ⟨exists_relative_boundary_of_quasiIso_gradedCochainComplexHom f hf hcomm,
    quasiIso_gradedCochainComplexHom_of_exists_relative_boundary f hf hcomm⟩

/-- **Quasi-isomorphisms of graded cochain complexes, on elements.** For gradings with
decompositions, the cochain map induced by a degree-preserving map `f` commuting with the
differentials is a quasi-isomorphism exactly when every relative cycle `(x, y)`, homogeneous or
not, with `dM x = 0` and `f x = dN y`, is a relative boundary `(dM u, f u + dN v)`. A relative
cycle splits into homogeneous ones
(`TauCeti.exists_differential_eq_and_add_eq_of_forall_homogeneous`), and the homogeneous
components of a relative boundary in the right degrees are again one
(`TauCeti.exists_mem_relative_boundary_of_forall_exists`). -/
theorem quasiIso_gradedCochainComplexHom_iff_forall_exists [DirectSum.Decomposition ℳ]
    [DirectSum.Decomposition 𝒩] (f : M →ₗ[R] N) (hf : LinearMap.IsHomogeneous f ℳ 𝒩 0)
    (hcomm : ∀ p (x : ℳ p), dN (f x) = f (dM x)) :
    QuasiIso (gradedCochainComplexHom (hdeg := hdeg) (hsq := hsq) (hdegN := hdegN)
        (hsqN := hsqN) f hf hcomm) ↔
      ∀ x y, dM x = 0 → f x = dN y → ∃ u v, dM u = x ∧ f u + dN v = y := by
  refine (quasiIso_gradedCochainComplexHom_iff f hf hcomm).trans
    ⟨fun h _ _ ↦ exists_differential_eq_and_add_eq_of_forall_homogeneous hdeg hdegN hf
      fun n x hx y hy hdx hxy ↦ ?_,
      fun h _ _ _ ↦ exists_mem_relative_boundary_of_forall_exists hdeg hdegN hf h⟩
  obtain ⟨u, -, v, -, huv⟩ := h (n - 1) x y (by rwa [sub_add_cancel]) hy hdx hxy
  exact ⟨u, v, huv⟩

end TauCeti
