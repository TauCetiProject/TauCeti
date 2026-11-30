/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Lattice.Full
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.DedekindDomain.Basic
public import TauCeti.LinearAlgebra.SesquilinearForm.DualSubmodule
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.Module
import TauCeti.Algebra.Module.Lattice
import TauCeti.Algebra.Module.LocalizedModule.Submodule

/-!
# Duals of lattices for a sesquilinear form

Let `R` be a domain with fraction field `K`, `σ` a ring endomorphism of `K` mapping `R` into itself
(`σ = id` is allowed), `V` a finite-dimensional `K`-space and `B` a form on `V`, `σ`-semilinear in
its first variable and `K`-linear in its second, which is `ε`-hermitian, `B w v = ε σ (B v w)` for a
sign `ε = ±1`, and nondegenerate; the symmetry then forces `σ` to be an involution
(`LinearMap.apply_apply_eq_self_of_separatingLeft`). The dual of an `R`-submodule `L` is
`L^∨ = {x ∈ V | B x y ∈ R for all y ∈ L}` (`LinearMap.dualSubmodule`). This file proves that duality
is an involution on the full lattices of `V` when `R` is a Dedekind domain: the dual of a full
lattice is a full lattice (`LinearMap.isFullLattice_dualSubmodule`) and `(L^∨)^∨ = L`
(`LinearMap.dualSubmodule_dualSubmodule`). Consequently duality exchanges sums and intersections of
full lattices (`LinearMap.dualSubmodule_sup` and `LinearMap.dualSubmodule_inf`).

No freeness and no integrality of `L` are assumed, which is the point: over the ring of integers of
a number field, lattices need not be free, and the dual of a hermitian or skew-hermitian lattice is
taken for lattices on which the form need not be integral.

The route goes through linear forms. The vector `x` gives the `K`-linear form `B x`, and
`x ↦ B x` is a `σ`-semilinear bijection of `V` onto its dual space
(`LinearMap.exists_eq_of_separatingRight`). Every `R`-linear form on a full lattice `L` extends
uniquely to a `K`-linear form on `V`, so `L^∨` is identified with the forms mapping `L` into `R`
(`LinearMap.exists_mem_dualSubmodule_apply_eq`). A vector `y` with `B x y ∈ R` for all `x ∈ L^∨`
therefore evaluates every `R`-linear form on `L` into `R`, and reflexivity of the finite projective
module `L` (every finitely generated torsion-free module over a Dedekind domain is projective)
produces a vector of `L` with the same evaluations, which is `y`
(`LinearMap.dualSubmodule_dualSubmodule_of_projective`). Finite generation of `L^∨` comes from a
basis of `V` inside `L` and its dual basis for `B` (`LinearMap.exists_dualBasis`): over a noetherian
`R`, the dual of the span of the basis lies in the span of the dual basis.

## Main statements

* `LinearMap.exists_eq_of_separatingRight`: for `σ` surjective and `B` separating in its second
  variable, every linear form on a finite-dimensional `V` is `B x` for some `x`.
* `LinearMap.exists_mem_dualSubmodule_apply_eq`: an `R`-linear form on a full lattice `L` is
  `B x` restricted to `L` for some `x ∈ L^∨`.
* `LinearMap.isFullLattice_dualSubmodule`: the dual of a full lattice is a full lattice.
* `LinearMap.dualSubmodule_dualSubmodule_of_projective`: `(L^∨)^∨ = L` for a projective full
  lattice `L`.
* `LinearMap.dualSubmodule_dualSubmodule`: `(L^∨)^∨ = L` for every full lattice over a Dedekind
  domain.
* `LinearMap.dualSubmodule_inf`: over a Dedekind domain, `(L ⊓ M)^∨ = L^∨ ⊔ M^∨` for full lattices.
* `LinearMap.dualSubmodule_comap_subtype`: for `V = Z ⊕ Z^⊥` with projection `P` onto `Z`, the dual
  of `M ∩ Z` inside `Z` is `P (M^∨)`; `LinearMap.isFullLattice_comap_subtype`: `M ∩ Z` is a full
  lattice of `Z`.
-/

public section

open Module

namespace LinearMap

section Riesz

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {σ : K →+* K} (B : V →ₛₗ[σ] V →ₗ[K] K)

/-- **Representation of linear forms by a sesquilinear form.** If `σ` is surjective and `B` is
separating in its second variable (`B x y = 0` for all `x` forces `y = 0`), then every linear form
on the finite-dimensional space `V` is `B x` for some vector `x`. -/
theorem exists_eq_of_separatingRight (hσ : Function.Surjective σ) (hB : B.SeparatingRight)
    (f : Dual K V) : ∃ x, B x = f := by
  let W : Submodule K (Dual K V) :=
    { carrier := Set.range B
      add_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨x + y, map_add B x y⟩
      zero_mem' := ⟨0, map_zero B⟩
      smul_mem' := by
        rintro a _ ⟨x, rfl⟩
        obtain ⟨b, rfl⟩ := hσ a
        exact ⟨b • x, map_smulₛₗ B b x⟩ }
  have hW : W.dualCoannihilator = ⊥ := by
    refine eq_bot_iff.2 fun y hy ↦ (Submodule.mem_bot K).2 (hB y fun x ↦ ?_)
    exact (Submodule.mem_dualCoannihilator y).1 hy (B x) ⟨x, rfl⟩
  have : W = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), hW,
      Submodule.dualAnnihilator_bot]
  have hf : f ∈ W := this ▸ Submodule.mem_top
  exact hf

end Riesz

section Hermitian

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {σ : K →+* K}
  {B : V →ₛₗ[σ] V →ₗ[K] K} {ε : ℤˣ}

/-- For an `ε`-hermitian form, separation in the first variable gives separation in the second. -/
theorem separatingRight_of_separatingLeft (hB : ∀ v w, B w v = ε • σ (B v w))
    (hnd : B.SeparatingLeft) : B.SeparatingRight := fun y hy ↦
  hnd y fun x ↦ by rw [hB x y, hy x, map_zero, smul_zero]

/-- An `ε`-hermitian form on a nonzero space, separating in its first variable, forces `σ` to be an
involution: applying the symmetry twice gives `B v w = σ (σ (B v w))`, and `B v w` takes every
value. -/
theorem apply_apply_eq_self_of_separatingLeft [Nontrivial V] (hB : ∀ v w, B w v = ε • σ (B v w))
    (hnd : B.SeparatingLeft) (a : K) : σ (σ a) = a := by
  have key (v w : V) : σ (σ (B v w)) = B v w := by
    have h := hB w v
    rw [hB v w] at h
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simpa using h.symm
    · simpa using h.symm
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨w, hw⟩ : ∃ w, B v w ≠ 0 := by
    by_contra! h
    exact hv (hnd v h)
  have := key v ((a * (B v w)⁻¹) • w)
  rwa [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hw, mul_one] at this

/-- The restriction of a form separating in its first variable to a subspace `Z` with
`V = Z ⊕ Z^⊥` is again separating in its first variable. -/
theorem separatingLeft_domRestrict₁₂_of_isCompl (hnd : B.SeparatingLeft) {Z : Submodule K V}
    (h : IsCompl Z (Z.orthogonalBilin B)) : (B.domRestrict₁₂ Z Z).SeparatingLeft := fun z hz ↦ by
  refine Subtype.ext (hnd z fun v ↦ ?_)
  obtain ⟨y, hy, q, hq, rfl⟩ := Submodule.mem_sup.1 (h.sup_eq_top ▸ Submodule.mem_top (x := v))
  rw [map_add, (Submodule.mem_orthogonalBilin.1 hq) z z.property, add_zero]
  exact hz ⟨y, hy⟩

end Hermitian

section Lattice

variable {R K V : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V] {σ : K →+* K}
  (B : V →ₛₗ[σ] V →ₗ[K] K) (hσ : ∀ r : R, σ (algebraMap R K r) ∈ (1 : Submodule R K))

/-- **Linear forms on a full lattice come from its dual.** Let `B` be separating in its second
variable and `σ` surjective. Every `R`-linear form `f` on a full lattice `L` is the restriction of
`B x` for a vector `x` of the dual `L^∨`. -/
theorem exists_mem_dualSubmodule_apply_eq (hσs : Function.Surjective σ) (hB : B.SeparatingRight)
    (L : Submodule R V) [L.IsFullLattice K] (f : L →ₗ[R] R) :
    ∃ x ∈ B.dualSubmodule hσ L, ∀ y : L, B x y = algebraMap R K (f y) := by
  have := Module.Finite.of_isFullLattice (A := K) L
  have := L.isLocalizedModule_subtype_of_span_eq_top (nonZeroDivisors R)
    (Submodule.IsFullLattice.span_eq_top (A := K))
  let fK : Dual K V :=
    IsLocalizedModule.mapExtendScalars (nonZeroDivisors R) L.subtype (Algebra.linearMap R K) K f
  have hfK (y : L) : fK y = algebraMap R K (f y) :=
    IsLocalizedModule.map_apply (nonZeroDivisors R) L.subtype (Algebra.linearMap R K) f y
  obtain ⟨x, hx⟩ := exists_eq_of_separatingRight B hσs hB fK
  refine ⟨x, mem_dualSubmodule.2 fun y hy ↦ ?_, fun y ↦ by rw [hx, hfK]⟩
  rw [hx, show y = ((⟨y, hy⟩ : L) : V) from rfl, hfK]
  exact Submodule.mem_one.2 ⟨_, rfl⟩

/-- A linear map into `K` whose values lie in `R` is the image of a linear map into `R`. -/
theorem exists_algebraMap_comp_eq {M : Type*} [AddCommGroup M] [Module R M] (φ : M →ₗ[R] K)
    (h : ∀ m, φ m ∈ (1 : Submodule R K)) : ∃ g : M →ₗ[R] R, ∀ m, algebraMap R K (g m) = φ m := by
  let e := LinearEquiv.ofInjective (Algebra.linearMap R K) (IsFractionRing.injective R K)
  refine ⟨e.symm.toLinearMap ∘ₗ
    φ.codRestrict (LinearMap.range (Algebra.linearMap R K)) fun m ↦ ?_, fun m ↦ ?_⟩
  · simpa [Submodule.one_eq_range] using h m
  · exact LinearEquiv.ofInjective_symm_apply (f := Algebra.linearMap R K)
      (h := IsFractionRing.injective R K) ⟨φ m, by simpa [Submodule.one_eq_range] using h m⟩

/-- Clearing denominators: for a finitely generated `R`-submodule `L` and a `K`-linear form `F`,
some nonzero scalar `c ∈ R` multiplies `F` into a form with values in `R` on `L`. -/
theorem exists_smul_apply_mem_one {L : Submodule R V} (hL : L.FG) (F : Dual K V) :
    ∃ c ∈ nonZeroDivisors R, ∀ y ∈ L, algebraMap R K c * F y ∈ (1 : Submodule R K) := by
  classical
  obtain ⟨s, rfl⟩ := hL
  obtain ⟨⟨c, hc⟩, hcs⟩ :=
    IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R) (s.image F)
  refine ⟨c, hc, fun y hy ↦ ?_⟩
  let G : V →ₗ[R] K := ((algebraMap R K c) • F).restrictScalars R
  have hle : Submodule.span R (s : Set V) ≤ (1 : Submodule R K).comap G := by
    refine Submodule.span_le.2 fun v hv ↦ ?_
    obtain ⟨r, hr⟩ := hcs (F v) (Finset.mem_image_of_mem F hv)
    exact Submodule.mem_one.2 ⟨r, by simpa [G, Algebra.smul_def] using hr⟩
  simpa [G, Algebra.smul_def] using hle hy

/-- **Integral forms separate vectors.** If every `K`-linear form taking values in `R` on a
finitely generated `R`-submodule `L` vanishes at `v`, then `v = 0`: clearing denominators makes any
form integral on `L` after multiplication by a nonzero scalar. -/
theorem eq_zero_of_forall_dual_apply_eq_zero {L : Submodule R V} (hL : L.FG)
    {v : V} (h : ∀ F : Dual K V, (∀ y ∈ L, F y ∈ (1 : Submodule R K)) → F v = 0) : v = 0 := by
  have : IsDomain R := (IsFractionRing.isDomain_iff_isField (R := R) (K := K)).2 (Field.toIsField K)
  refine (Module.forall_dual_apply_eq_zero_iff K v).1 fun F ↦ ?_
  obtain ⟨c, hc, hcL⟩ := exists_smul_apply_mem_one hL F
  have := h (algebraMap R K c • F) fun y hy ↦ by simpa [Algebra.smul_def] using hcL y hy
  rw [LinearMap.smul_apply, smul_eq_mul] at this
  exact (mul_eq_zero.1 this).resolve_left (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hc)

end Lattice

section DualBasis

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {σ : K →+* K} (B : V →ₛₗ[σ] V →ₗ[K] K)

/-- **Dual bases.** If `σ` is surjective and `B` is separating in its second variable, every basis
`b` of `V` has a dual basis `e` for `B`: `B (e i) (b j)` is `1` if `i = j` and `0` otherwise. -/
theorem exists_dualBasis (hσs : Function.Surjective σ) (hB : B.SeparatingRight) {ι : Type*}
    [DecidableEq ι] (b : Basis ι K V) :
    ∃ e : ι → V, ∀ i j, B (e i) (b j) = if i = j then 1 else 0 := by
  choose e he using fun i ↦ exists_eq_of_separatingRight B hσs hB (b.coord i)
  refine ⟨e, fun i j ↦ ?_⟩
  rw [he, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

omit [FiniteDimensional K V] in
/-- **Expansion in a dual basis.** For an involution `σ`, a form `B` separating in its first
variable, a finite basis `b` and a dual basis `e` for `B`, every vector is
`x = ∑ j, σ (B x (b j)) • e j`. -/
theorem eq_sum_dualBasis (hσ₂ : ∀ a, σ (σ a) = a) (hB : B.SeparatingLeft) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Basis ι K V) {e : ι → V}
    (he : ∀ i j, B (e i) (b j) = if i = j then 1 else 0) (x : V) :
    x = ∑ j, σ (B x (b j)) • e j := by
  rw [← sub_eq_zero]
  refine hB _ fun y ↦ ?_
  have : B (x - ∑ j, σ (B x (b j)) • e j) = 0 := by
    refine b.ext fun k ↦ ?_
    simp [map_sub, map_sum, map_smulₛₗ, hσ₂, he]
  rw [this, LinearMap.zero_apply]

end DualBasis

section DualLattice

variable {R K V : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V] {σ : K →+* K}
  {B : V →ₛₗ[σ] V →ₗ[K] K} {hσ : ∀ r : R, σ (algebraMap R K r) ∈ (1 : Submodule R K)} {ε : ℤˣ}

omit [IsFractionRing R K] in
/-- The dual of the `R`-span of a basis `b` lies in the `R`-span of a dual basis `e` for `B`. -/
theorem dualSubmodule_span_le_span_dualBasis (hσ₂ : ∀ a, σ (σ a) = a)
    (hB : B.SeparatingLeft) {ι : Type*} [Finite ι] [DecidableEq ι] (b : Basis ι K V)
    {e : ι → V} (he : ∀ i j, B (e i) (b j) = if i = j then 1 else 0) :
    B.dualSubmodule hσ (Submodule.span R (Set.range b)) ≤ Submodule.span R (Set.range e) := by
  have := Fintype.ofFinite ι
  intro x hx
  rw [eq_sum_dualBasis B hσ₂ hB b he x]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  obtain ⟨r, hr⟩ :=
    Submodule.mem_one.1 (mem_dualSubmodule.1 hx (b j) (Submodule.subset_span ⟨j, rfl⟩))
  obtain ⟨t, ht⟩ := Submodule.mem_one.1 (hσ r)
  rw [← hr, ← ht, algebraMap_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

variable [IsNoetherianRing R]

/-- **The dual of a full lattice is a full lattice.** Let `R` be a noetherian domain with fraction
field `K`, `σ` a ring endomorphism of `K` with `σ(R) ⊆ R` and `B` an `ε`-hermitian form, separating
in its first variable. Then the dual `L^∨` of a full lattice `L` is a full lattice. -/
theorem isFullLattice_dualSubmodule (hB : ∀ v w, B w v = ε • σ (B v w))
    (hnd : B.SeparatingLeft) (L : Submodule R V) [L.IsFullLattice K] :
    (B.dualSubmodule hσ L).IsFullLattice K := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact Subsingleton.elim L (B.dualSubmodule hσ L) ▸ inferInstance
  have hσ₂ := apply_apply_eq_self_of_separatingLeft hB hnd
  have : IsDomain R := (IsFractionRing.isDomain_iff_isField (R := R) (K := K)).2 (Field.toIsField K)
  have := Module.Finite.of_isFullLattice (A := K) L
  have hσs : Function.Surjective σ := fun a ↦ ⟨σ a, hσ₂ a⟩
  have hsep := separatingRight_of_separatingLeft hB hnd
  have hloc := L.isLocalizedModule_subtype_of_span_eq_top (nonZeroDivisors R)
    (Submodule.IsFullLattice.span_eq_top (A := K))
  -- a basis of `V` inside `L`
  let b₀ := Module.finBasis K V
  choose p hp using fun i ↦ hloc.surj (b₀ i)
  have hunit (i : Fin (finrank K V)) : IsUnit (algebraMap R K ((p i).snd : R)) :=
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (p i).snd.property).isUnit
  let b := b₀.isUnitSMul hunit
  have hb (i) : b i ∈ L := by
    have : b i = ((p i).fst : V) := by
      rw [Basis.isUnitSMul_apply, algebraMap_smul]
      exact hp i
    exact this ▸ (p i).fst.property
  obtain ⟨e, he⟩ := exists_dualBasis B hσs hsep b
  have hle : B.dualSubmodule hσ L ≤ Submodule.span R (Set.range e) :=
    (dualSubmodule_anti B hσ (Submodule.span_le.2 (Set.range_subset_iff.2 hb))).trans
      (dualSubmodule_span_le_span_dualBasis hσ₂ hnd b he)
  have : (Submodule.span R (Set.range e)).IsLattice K :=
    Submodule.IsLattice.of_fg K (Submodule.fg_span (Set.finite_range e))
  have : (B.dualSubmodule hσ L).IsLattice K := Submodule.IsLattice.mono K hle
  refine ⟨eq_top_iff.2 fun v _ ↦ ?_⟩
  obtain ⟨c, hc, hcL⟩ :=
    exists_smul_apply_mem_one (Submodule.IsLattice.fg (A := K) L) (B v)
  have hc0 : algebraMap R K c ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hc
  have hmem : σ (algebraMap R K c) • v ∈ B.dualSubmodule hσ L :=
    mem_dualSubmodule.2 fun y hy ↦ by
      rw [map_smulₛₗ, LinearMap.smul_apply, hσ₂, smul_eq_mul]
      exact hcL y hy
  have hσc : σ (algebraMap R K c) ≠ 0 := (map_ne_zero σ).2 hc0
  have := Submodule.smul_mem (Submodule.span K (B.dualSubmodule hσ L : Set V))
    (σ (algebraMap R K c))⁻¹ (Submodule.subset_span hmem)
  rwa [smul_smul, inv_mul_cancel₀ hσc, one_smul] at this

omit [IsNoetherianRing R] in
/-- **Double duality for projective lattices.** Let `R` be a domain with fraction field `K`, `σ`
a ring endomorphism of `K` with `σ(R) ⊆ R` and `B` an `ε`-hermitian form, separating in its first
variable. A full lattice `L` that is projective as an `R`-module satisfies `(L^∨)^∨ = L`. -/
theorem dualSubmodule_dualSubmodule_of_projective (hB : ∀ v w, B w v = ε • σ (B v w))
    (hnd : B.SeparatingLeft) (L : Submodule R V) [L.IsFullLattice K] [Module.Projective R L] :
    B.dualSubmodule hσ (B.dualSubmodule hσ L) = L := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact Subsingleton.elim _ _
  have hσ₂ := apply_apply_eq_self_of_separatingLeft hB hnd
  have : IsDomain R := (IsFractionRing.isDomain_iff_isField (R := R) (K := K)).2 (Field.toIsField K)
  have := Module.Finite.of_isFullLattice (A := K) L
  have : Module.Finite R L := Submodule.IsLattice.finite (A := K) L
  have hσs : Function.Surjective σ := fun a ↦ ⟨σ a, hσ₂ a⟩
  have hsep := separatingRight_of_separatingLeft hB hnd
  have hloc := L.isLocalizedModule_subtype_of_span_eq_top (nonZeroDivisors R)
    (Submodule.IsFullLattice.span_eq_top (A := K))
  have hspan : Submodule.span K (L : Set V) = ⊤ := Submodule.IsFullLattice.span_eq_top (A := K)
  refine le_antisymm (fun y hy ↦ ?_) fun x hx ↦
    (mem_dualSubmodule_iff_flip hB).2 fun z hz ↦ mem_dualSubmodule.1 hz x hx
  have hy' := (mem_dualSubmodule_iff_flip hB).1 hy
  -- extension of `R`-linear forms on `L` to `K`-linear forms on `V`
  let ext : Dual R L →ₗ[R] Dual K V :=
    IsLocalizedModule.mapExtendScalars (nonZeroDivisors R) L.subtype (Algebra.linearMap R K) K
  have hext (g : Dual R L) (l : L) : ext g l = algebraMap R K (g l) :=
    IsLocalizedModule.map_apply (nonZeroDivisors R) L.subtype (Algebra.linearMap R K) g l
  -- the extension of an `R`-linear form is `B x` for some `x ∈ L^∨`, so it is integral at `y`
  have hint (g : Dual R L) : ext g y ∈ (1 : Submodule R K) := by
    obtain ⟨x, hx, hxg⟩ := exists_mem_dualSubmodule_apply_eq B hσ hσs hsep L g
    have : B x = ext g := LinearMap.ext_on hspan fun v hv ↦ by
      rw [show v = ((⟨v, hv⟩ : L) : V) from rfl, hext]
      exact hxg ⟨v, hv⟩
    exact this ▸ hy' x hx
  let φ : Dual R L →ₗ[R] K := (LinearMap.applyₗ y).restrictScalars R ∘ₗ ext
  obtain ⟨ev, hev⟩ := exists_algebraMap_comp_eq φ hint
  -- reflexivity of the projective module `L`
  let l : L := (Module.evalEquiv R L).symm ev
  have hl (g : Dual R L) : g l = ev g := by
    have : Module.evalEquiv R L l = ev := (Module.evalEquiv R L).apply_symm_apply ev
    rw [← this, Module.evalEquiv_apply, Module.Dual.eval_apply]
  -- `y - l` is killed by every linear form, hence is zero
  have hzero : y - l = 0 := by
    refine eq_zero_of_forall_dual_apply_eq_zero (K := K) (Submodule.IsLattice.fg (A := K) L)
      fun F hF ↦ ?_
    obtain ⟨g, hg⟩ := exists_algebraMap_comp_eq (F.restrictScalars R ∘ₗ L.subtype)
      fun v ↦ hF v v.property
    have hgF : ext g = F := LinearMap.ext_on hspan fun v hv ↦ by
      rw [show v = ((⟨v, hv⟩ : L) : V) from rfl, hext]
      exact hg ⟨v, hv⟩
    have h1 : ext g y = algebraMap R K (g l) := by
      rw [hl, hev]
      rfl
    rw [← hgF, map_sub, h1, hext, sub_self]
  rw [sub_eq_zero.1 hzero]
  exact l.property

end DualLattice

section Dedekind

variable {R K V : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
  {σ : K →+* K} {B : V →ₛₗ[σ] V →ₗ[K] K}
  {hσ : ∀ r : R, σ (algebraMap R K r) ∈ (1 : Submodule R K)} {ε : ℤˣ}

/-- Over a Dedekind domain every full lattice in a `K`-space is a projective `R`-module, being
finitely generated and torsion-free. -/
theorem projective_of_isFullLattice (L : Submodule R V) [L.IsFullLattice K] :
    Module.Projective R L := by
  have : Module.Finite R L := Submodule.IsLattice.finite (A := K) L
  have : Module.IsTorsionFree R L := by
    refine Module.isTorsionFree_iff_smul_eq_zero.2 fun r v h ↦ ?_
    have h' : algebraMap R K r • (v : V) = 0 := by
      rw [algebraMap_smul]
      exact congrArg Subtype.val h
    rcases smul_eq_zero.1 h' with h₁ | h₂
    · exact Or.inl ((map_eq_zero_iff _ (IsFractionRing.injective R K)).1 h₁)
    · exact Or.inr (Subtype.ext h₂)
  have : Module.FinitePresentation R L := Module.finitePresentation_of_finite R L
  exact Module.Flat.projective_of_finitePresentation

/-- **Double duality for lattices over a Dedekind domain.** Let `R` be a Dedekind domain with
fraction field `K`, `σ` a ring endomorphism of `K` with `σ(R) ⊆ R` and `B` an `ε`-hermitian form,
separating in its first variable. Every full lattice `L`, free or not, integral or not, satisfies
`(L^∨)^∨ = L`. -/
theorem dualSubmodule_dualSubmodule (hB : ∀ v w, B w v = ε • σ (B v w))
    (hnd : B.SeparatingLeft) (L : Submodule R V) [L.IsFullLattice K] :
    B.dualSubmodule hσ (B.dualSubmodule hσ L) = L :=
  have := projective_of_isFullLattice (K := K) L
  dualSubmodule_dualSubmodule_of_projective hB hnd L

/-- Over a Dedekind domain the dual of an intersection of full lattices is the sum of their
duals: `(L ⊓ M)^∨ = L^∨ ⊔ M^∨`. -/
theorem dualSubmodule_inf (hB : ∀ v w, B w v = ε • σ (B v w))
    (hnd : B.SeparatingLeft) (L M : Submodule R V) [L.IsFullLattice K] [M.IsFullLattice K] :
    B.dualSubmodule hσ (L ⊓ M) = B.dualSubmodule hσ L ⊔ B.dualSubmodule hσ M := by
  have := isFullLattice_dualSubmodule (hσ := hσ) hB hnd L
  have := isFullLattice_dualSubmodule (hσ := hσ) hB hnd M
  rw [← dualSubmodule_dualSubmodule (hσ := hσ) hB hnd
    (B.dualSubmodule hσ L ⊔ B.dualSubmodule hσ M), dualSubmodule_sup,
    dualSubmodule_dualSubmodule hB hnd, dualSubmodule_dualSubmodule hB hnd]

/-- **Projection and intersection, the second duality.** Let `R` be a Dedekind domain, `B` an
`ε`-hermitian form separating in its first variable, and `Z` a subspace with `V = Z ⊕ Z^⊥`, `P` the
projection onto `Z` along `Z^⊥`. For a full lattice `M` of `V`, the dual of `M ∩ Z` taken inside
`Z` for the restricted form is `P (M^∨)`. The first duality, `(P M)^∨ = M^∨ ∩ Z` for every
submodule `M`, is `LinearMap.dualSubmodule_map_projectionOnto_orthogonalBilin`. -/
theorem dualSubmodule_comap_subtype (hB : ∀ v w, B w v = ε • σ (B v w))
    (hnd : B.SeparatingLeft) {Z : Submodule K V} (h : IsCompl Z (Z.orthogonalBilin B))
    (M : Submodule R V) [M.IsFullLattice K] :
    (B.domRestrict₁₂ Z Z).dualSubmodule hσ (M.comap (Z.subtype.restrictScalars R)) =
      (B.dualSubmodule hσ M).map ((Z.projectionOnto _ h).restrictScalars R) := by
  have := isFullLattice_dualSubmodule (hσ := hσ) hB hnd M
  have hP := Submodule.isFullLattice_map (A := K) (B.dualSubmodule hσ M) (Z.projectionOnto _ h)
    (Submodule.projectionOnto_surjective h)
  have hZB : ∀ v w : Z, B.domRestrict₁₂ Z Z w v = ε • σ (B.domRestrict₁₂ Z Z v w) :=
    fun v w ↦ hB v w
  have hZnd := separatingLeft_domRestrict₁₂_of_isCompl hnd h
  rw [← dualSubmodule_dualSubmodule (hσ := hσ) hZB hZnd
      ((B.dualSubmodule hσ M).map ((Z.projectionOnto _ h).restrictScalars R)),
    dualSubmodule_map_projectionOnto_orthogonalBilin, dualSubmodule_dualSubmodule hB hnd]

/-- In the setting of `LinearMap.dualSubmodule_comap_subtype`, the intersection `M ∩ Z` of a full
lattice of `V` with a subspace `Z` satisfying `V = Z ⊕ Z^⊥` is a full lattice of `Z`, being the
dual of the full lattice `P (M^∨)`. (The projection `P M` is a full lattice of `Z` by
`Submodule.isFullLattice_map`.) -/
theorem isFullLattice_comap_subtype (hσ : ∀ r : R, σ (algebraMap R K r) ∈ (1 : Submodule R K))
    (hB : ∀ v w, B w v = ε • σ (B v w))
    (hnd : B.SeparatingLeft) {Z : Submodule K V} (h : IsCompl Z (Z.orthogonalBilin B))
    (M : Submodule R V) [M.IsFullLattice K] :
    (M.comap (Z.subtype.restrictScalars R)).IsFullLattice K := by
  have := isFullLattice_dualSubmodule (hσ := hσ) hB hnd M
  have := Submodule.isFullLattice_map (A := K) (B.dualSubmodule hσ M) (Z.projectionOnto _ h)
    (Submodule.projectionOnto_surjective h)
  have hZB : ∀ v w : Z, B.domRestrict₁₂ Z Z w v = ε • σ (B.domRestrict₁₂ Z Z v w) :=
    fun v w ↦ hB v w
  have hZnd := separatingLeft_domRestrict₁₂_of_isCompl hnd h
  have hdual := (dualSubmodule_map_projectionOnto_orthogonalBilin B hσ h
    (B.dualSubmodule hσ M)).trans (by rw [dualSubmodule_dualSubmodule hB hnd])
  rw [← hdual]
  exact isFullLattice_dualSubmodule hZB hZnd _

end Dedekind

end LinearMap
