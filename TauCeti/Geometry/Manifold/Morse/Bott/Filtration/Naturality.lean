/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.FirstDifferential
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Homotopy
public import TauCeti.Algebra.Homology.Embedding.Regrade
public import TauCeti.Algebra.Homology.Embedding.Restriction.Homotopy
import TauCeti.Algebra.Homology.Embedding.Restriction.Homology
import TauCeti.Algebra.Homology.SpectralSequence.Comparison

/-!
# Naturality of the critical-value spectral sequence of Bott complexes

Let `B` and `B'` be Bott chain data whose pushforwards strictly lower the critical values `v` and
`v'`, so that their Bott complexes carry the critical-value filtrations
(`TauCeti.BottChainData.filtration`) and the critical-value spectral sequences
(`TauCeti.BottChainData.spectralSequence`) for cut values `a, a' : ℤ → ℝ`. A chain map
`φ : C(B) ⟶ C(B')` of Bott complexes need not respect these filtrations: it does when it carries
every chain supported on the components of value at most `a q` to a chain supported on the
components of value at most `a' q` (`TauCeti.BottChainData.MapsSublevel`). This file shows that
such a filtered chain map induces a morphism of critical-value spectral sequences, and computes it
on the first page and on the abutment.

* **Sublevels and bands.** If `φ` carries the sublevel `b` into the sublevel `b'`, it restricts to
  a chain map of the Bott complexes of the sublevels (`TauCeti.BottChainData.sublevelMap`). If it
  also carries the sublevel `b₀` into the sublevel `b₀'`, then following `φ` by the restriction to
  the band `Ioc b₀' b₁'` is a chain map from the Bott complex of the band `Ioc b₀ b₁` to that of
  the band `Ioc b₀' b₁'` (`TauCeti.BottChainData.bandMap`): it sends a chain `x` of the band to the
  part of `φ x` on the band. It is compatible with the restrictions of the sublevel complexes to
  the bands (`TauCeti.BottChainData.bandSequence_g_comp_bandMap`).
* **The morphism of spectral sequences.** A chain map carrying each sublevel `a q` into the
  sublevel `a' q` induces a morphism of filtrations (`TauCeti.BottChainData.filtrationMap`) and so
  a morphism of the critical-value spectral sequences
  (`TauCeti.BottChainData.spectralSequenceMap`), functorial in `φ`
  (`TauCeti.BottChainData.spectralSequenceMap_id`,
  `TauCeti.BottChainData.spectralSequenceMap_comp`).
* **The first page.** Under the identifications of the first pages with the homology of the bands
  (`TauCeti.BottChainData.spectralSequenceFirstPageXIso`), the morphism is the map in homology of
  the band map (`TauCeti.BottChainData.spectralSequenceFirstPageXIso_hom_naturality`). So if the
  band maps induce isomorphisms in homology, the morphism is an isomorphism of spectral sequences
  (`TauCeti.BottChainData.isIso_spectralSequenceMap`). For Bott data with zero boundaries, whose
  first pages are the chains of the bands, the morphism is the band map itself
  (`TauCeti.BottChainData.spectralSequenceFirstPageXIsoX_hom_naturality`).
* **The abutment.** Under the identifications of the abutments with the homology of the Bott
  complexes (`TauCeti.BottChainData.filtrationAbutmentIso`), the morphism of spectral objects is the
  map in homology of `φ` (`TauCeti.BottChainData.filtrationAbutmentIso_hom_naturality`).
* **Isomorphisms.** An isomorphism of Bott complexes which, as well as its inverse, respects the
  filtrations induces an isomorphism of critical-value spectral sequences
  (`TauCeti.BottChainData.spectralSequenceIso`).
* **Filtered homotopies.** A homotopy between such chain maps carries the sublevel `b` into the
  sublevel `b'` when each of its components does (`TauCeti.BottChainData.HomotopyMapsSublevel`);
  this is preserved by reversing and concatenating homotopies and by composing them with chain maps
  respecting the sublevels (`TauCeti.BottChainData.HomotopyMapsSublevel.trans`,
  `TauCeti.BottChainData.HomotopyMapsSublevel.compRight`).
  If it carries each sublevel `a q` into the sublevel `a' q`, it is a filtered homotopy of the
  critical-value filtrations (`TauCeti.BottChainData.isFiltered_restriction`), so the two chain
  maps induce the same morphism of spectral objects and of spectral sequences
  (`TauCeti.BottChainData.spectralObjectMap_filtrationMap_eq_of_homotopy`,
  `TauCeti.BottChainData.spectralSequenceMap_eq_of_homotopy`), and a homotopy equivalence whose
  maps and homotopies all respect the sublevels induces an isomorphism of spectral sequences
  (`TauCeti.BottChainData.spectralSequenceIsoOfHomotopyEquiv`). If the homotopy only carries each
  sublevel `a q` into the sublevel `a' (q + s)`, the two maps agree on every page `r ≥ s + 2`
  (`TauCeti.BottChainData.spectralSequenceMap_hom_eq_of_homotopy`), and such homotopy equivalences
  induce isomorphisms on those pages
  (`TauCeti.BottChainData.isIso_spectralSequenceMap_hom_of_homotopyEquiv`). These are the general
  statements of `TauCeti.Algebra.Homology.SpectralSequence.Filtered.Homotopy`, transported to the
  critical-value filtrations through the regrading of homotopies (`Homotopy.restriction`).

Filtered comparison maps relate, for instance, the Bott complexes of the symmetric and the sheared
metric on the torus, whose spectral sequences are compared this way in
`TauCeti.Geometry.Manifold.Morse.Bott.Examples.ShearedTorus.Comparison`.

The construction of the morphism of spectral sequences and of the comparison theorem follows the
filtered-space analogue `TauCeti.filteredSpaceSpectralSequenceMap` (with
`TauCeti.isIso_filteredSpaceSpectralSequenceMap`) in
`TauCeti.AlgebraicTopology.Singular.FilteredSpace.Basic`.

## Main definitions

* `TauCeti.BottChainData.MapsSublevel`: a chain map carries a sublevel into a sublevel.
* `TauCeti.BottChainData.sublevelMap`, `TauCeti.BottChainData.bandMap`: the chain maps induced on
  the Bott complexes of sublevels and of bands.
* `TauCeti.BottChainData.filtrationMap`, `TauCeti.BottChainData.spectralSequenceMap`: the induced
  morphisms of critical-value filtrations and spectral sequences.
* `TauCeti.BottChainData.spectralSequenceIso`: the isomorphism of spectral sequences induced by a
  filtered isomorphism of Bott complexes.
* `TauCeti.BottChainData.HomotopyMapsSublevel`: a homotopy carries a sublevel into a sublevel.
* `TauCeti.BottChainData.spectralSequenceIsoOfHomotopyEquiv`: the isomorphism of spectral sequences
  induced by a filtered homotopy equivalence of Bott complexes.

## Main results

* `TauCeti.BottChainData.spectralSequenceFirstPageXIso_hom_naturality`: on the first page, the
  morphism of spectral sequences is the map in homology of the band maps.
* `TauCeti.BottChainData.spectralSequenceFirstPageXIsoX_hom_naturality`: for zero boundaries, on
  the first page identified with the chains of the bands, it is the band map itself.
* `TauCeti.BottChainData.filtrationAbutmentIso_hom_naturality`: on the abutment, it is the map in
  homology of `φ`.
* `TauCeti.BottChainData.isIso_spectralSequenceMap`: the comparison theorem on the first page.
* `TauCeti.BottChainData.spectralSequenceMap_eq_of_homotopy`: filtered homotopic chain maps induce
  the same morphism of spectral sequences.
* `TauCeti.BottChainData.spectralSequenceMap_hom_eq_of_homotopy`: chain maps homotopic through a
  homotopy raising the sublevels by `s` induce the same morphism on the pages `r ≥ s + 2`.
* `TauCeti.BottChainData.isIso_spectralSequenceMap_hom_of_homotopyEquiv`: a homotopy equivalence
  raising the sublevels by `s` induces isomorphisms on the pages `r ≥ s + 2`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.4 (the filtrations of the Morse–Bott complex and their
  spectral sequences).
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Section 2.2 and Theorem 3.4 (morphisms of filtered complexes and the comparison theorem).
* H. Cartan, S. Eilenberg, *Homological Algebra*, Princeton University Press, 1956, Chapter XV,
  §3 (homotopies raising the filtration).
-/

public section

open CategoryTheory Limits HomologicalComplex Set

universe u v

namespace TauCeti

namespace BottChainData

-- The Bott complexes of `B` and `B'` live in the same category of modules, so their components
-- and chains share universes.
variable {R : Type*} [Ring R]
  {ι : Type u} [Fintype ι] {M : ι → Type v} [∀ C, AddCommGroup (M C)] [∀ C, Module R (M C)]
  {ι' : Type u} [Fintype ι'] {M' : ι' → Type v} [∀ C, AddCommGroup (M' C)]
  [∀ C, Module R (M' C)]
  {B : BottChainData R ι M} {B' : BottChainData R ι' M'}
  {S : ∀ C, ℤ → Submodule R (M C)} {S' : ∀ C, ℤ → Submodule R (M' C)}
  {hboundary : ∀ C j, ∀ x ∈ S C j, B.boundary C x ∈ S C (j - 1)}
  {hpushforward : ∀ C D j, ∀ x ∈ S C j,
    B.pushforward C D x ∈ S D (j + bottDegreeShift B.rank C D)}
  {hboundary' : ∀ C j, ∀ x ∈ S' C j, B'.boundary C x ∈ S' C (j - 1)}
  {hpushforward' : ∀ C D j, ∀ x ∈ S' C j,
    B'.pushforward C D x ∈ S' D (j + bottDegreeShift B'.rank C D)}

/-- **The chains of the components of `p`**: a chain has total degree `k` on the components of `p`
exactly when it has total degree `k` and vanishes on the components outside `p`. -/
theorem mem_restrict_totalDegree_iff (B : BottChainData R ι M) (p : ι → Prop) [DecidablePred p]
    (hp : ∀ C E D, p C → p D → ¬p E → B.pushforward E D ∘ₗ B.pushforward C E = 0) {k : ℤ}
    {x : ∀ C, M C} :
    x ∈ (B.restrict p hp).totalDegree (restrictGrading p S) k ↔
      x ∈ B.totalDegree S k ∧ ∀ C, ¬p C → x C = 0 := by
  refine ⟨fun hx ↦ ⟨B.restrict_totalDegree_le_totalDegree p hp k hx,
    fun C hC ↦ B.apply_eq_zero_of_mem_restrict_totalDegree p hp hx hC⟩, fun ⟨hx, h⟩ ↦ ?_⟩
  rw [mem_totalDegree_iff] at hx ⊢
  intro C
  by_cases hC : p C
  · rw [restrictGrading_of_pos S hC, restrict_rank]
    exact hx C
  · rw [h C hC]
    exact Submodule.zero_mem _

/-- The part on the components of `p` of a chain of total degree `k` is a chain of total degree `k`
on the components of `p`. -/
theorem restrictProj_mem_restrict_totalDegree (B : BottChainData R ι M) (p : ι → Prop)
    [DecidablePred p]
    (hp : ∀ C E D, p C → p D → ¬p E → B.pushforward E D ∘ₗ B.pushforward C E = 0) {k : ℤ}
    {x : ∀ C, M C} (hx : x ∈ B.totalDegree S k) :
    restrictProj R p x ∈ (B.restrict p hp).totalDegree (restrictGrading p S) k :=
  (mem_totalDegree_iff _ _).2 fun C ↦ restrictProj_apply_mem_restrictGrading (q := fun _ ↦ True) _
    (by
      rw [restrictGrading_of_pos (p := fun _ ↦ True) _ trivial]
      simpa using (mem_totalDegree_iff _ _).1 hx C)
    fun _ _ ↦ trivial

/-! ### Chain maps respecting sublevels -/

section MapsSublevel

variable (v : ι → ℝ) (v' : ι' → ℝ)

/-- **A chain map of Bott complexes carries the sublevel `b` into the sublevel `b'`** of the
critical values `v` and `v'` when it sends every chain supported on the components of value at most
`b` to a chain supported on the components of value at most `b'`. -/
def MapsSublevel
    (φ : B.chainComplex hboundary hpushforward ⟶ B'.chainComplex hboundary' hpushforward')
    (b b' : ℝ) : Prop :=
  ∀ k (x : B.totalDegree S k), (∀ C, b < v C → x.val C = 0) →
    ∀ D, b' < v' D → ((φ.f k).hom x : B'.totalDegree S' k).val D = 0

/-- A chain map carries the sublevel `b` into the sublevel `b'` exactly when it sends every chain
supported on the components of value at most `b` to a chain supported on the components of value
at most `b'`. -/
theorem mapsSublevel_iff
    {φ : B.chainComplex hboundary hpushforward ⟶ B'.chainComplex hboundary' hpushforward'}
    {b b' : ℝ} :
    MapsSublevel v v' φ b b' ↔ ∀ k (x : B.totalDegree S k), (∀ C, b < v C → x.val C = 0) →
      ∀ D, b' < v' D → ((φ.f k).hom x : B'.totalDegree S' k).val D = 0 :=
  Iff.rfl

/-- The identity carries every sublevel into itself. -/
theorem mapsSublevel_id (b : ℝ) :
    MapsSublevel v v (𝟙 (B.chainComplex hboundary hpushforward)) b b :=
  fun _ _ hx D hD ↦ hx D hD

variable {ι'' : Type u} [Fintype ι''] {M'' : ι'' → Type v} [∀ C, AddCommGroup (M'' C)]
  [∀ C, Module R (M'' C)] {B'' : BottChainData R ι'' M''} {S'' : ∀ C, ℤ → Submodule R (M'' C)}
  {hboundary'' : ∀ C j, ∀ x ∈ S'' C j, B''.boundary C x ∈ S'' C (j - 1)}
  {hpushforward'' : ∀ C D j, ∀ x ∈ S'' C j,
    B''.pushforward C D x ∈ S'' D (j + bottDegreeShift B''.rank C D)}
  {v v'} {v'' : ι'' → ℝ}

/-- Chain maps carrying the sublevel `b` into `b'` and `b'` into `b''` compose to a chain map
carrying `b` into `b''`. -/
theorem MapsSublevel.comp
    {φ : B.chainComplex hboundary hpushforward ⟶ B'.chainComplex hboundary' hpushforward'}
    {ψ : B'.chainComplex hboundary' hpushforward' ⟶ B''.chainComplex hboundary'' hpushforward''}
    {b b' b'' : ℝ} (hφ : MapsSublevel v v' φ b b') (hψ : MapsSublevel v' v'' ψ b' b'') :
    MapsSublevel v v'' (φ ≫ ψ) b b'' :=
  fun k x hx ↦ hψ k ((φ.f k).hom x) (hφ k x hx)

end MapsSublevel

/-! ### Homotopies respecting sublevels -/

section HomotopyMapsSublevel

variable (v : ι → ℝ) (v' : ι' → ℝ)

/-- **A homotopy between chain maps of Bott complexes carries the sublevel `b` into the sublevel
`b'`** of the critical values `v` and `v'` when each of its components sends every chain supported
on the components of value at most `b` to a chain supported on the components of value at most
`b'`. -/
def HomotopyMapsSublevel
    {φ ψ : B.chainComplex hboundary hpushforward ⟶ B'.chainComplex hboundary' hpushforward'}
    (h : Homotopy φ ψ) (b b' : ℝ) : Prop :=
  ∀ k l (x : B.totalDegree S k), (∀ C, b < v C → x.val C = 0) →
    ∀ D, b' < v' D → ((h.hom k l).hom x : B'.totalDegree S' l).val D = 0

/-- A homotopy carries the sublevel `b` into the sublevel `b'` exactly when each of its components
sends every chain supported on the components of value at most `b` to a chain supported on the
components of value at most `b'`. -/
theorem homotopyMapsSublevel_iff
    {φ ψ : B.chainComplex hboundary hpushforward ⟶ B'.chainComplex hboundary' hpushforward'}
    {h : Homotopy φ ψ} {b b' : ℝ} :
    HomotopyMapsSublevel v v' h b b' ↔ ∀ k l (x : B.totalDegree S k),
      (∀ C, b < v C → x.val C = 0) →
        ∀ D, b' < v' D → ((h.hom k l).hom x : B'.totalDegree S' l).val D = 0 :=
  Iff.rfl

/-- The constant homotopy of a chain map, whose components are zero, carries every sublevel into
every sublevel. -/
theorem homotopyMapsSublevel_refl
    (φ : B.chainComplex hboundary hpushforward ⟶ B'.chainComplex hboundary' hpushforward')
    (b b' : ℝ) : HomotopyMapsSublevel v v' (Homotopy.refl φ) b b' :=
  -- the components of `Homotopy.refl φ` are zero, so they send every chain to zero
  fun _ _ _ _ _ _ ↦ rfl

variable {v v'}

/-- The reverse of a homotopy carrying the sublevel `b` into the sublevel `b'` carries `b` into
`b'`. -/
theorem HomotopyMapsSublevel.symm
    {φ ψ : B.chainComplex hboundary hpushforward ⟶ B'.chainComplex hboundary' hpushforward'}
    {h : Homotopy φ ψ} {b b' : ℝ} (hh : HomotopyMapsSublevel v v' h b b') :
    HomotopyMapsSublevel v v' h.symm b b' :=
  -- The chains `x` are elements of the terms of the Bott complex only up to unfolding, which
  -- blocks rewriting with `LinearMap.neg_apply`; the components of `h.symm` are negated pointwise.
  fun k l x hx D hD ↦ (congrArg Neg.neg (hh k l x hx D hD)).trans neg_zero

/-- The concatenation of two homotopies carrying the sublevel `b` into the sublevel `b'` carries
`b` into `b'`. -/
theorem HomotopyMapsSublevel.trans
    {φ ψ χ : B.chainComplex hboundary hpushforward ⟶ B'.chainComplex hboundary' hpushforward'}
    {h : Homotopy φ ψ} {h' : Homotopy ψ χ} {b b' : ℝ} (hh : HomotopyMapsSublevel v v' h b b')
    (hh' : HomotopyMapsSublevel v v' h' b b') :
    HomotopyMapsSublevel v v' (h.trans h') b b' :=
  -- The chains `x` are elements of the terms of the Bott complex only up to unfolding, which
  -- blocks rewriting with `LinearMap.add_apply`; the components of `h.trans h'` add pointwise.
  fun k l x hx D hD ↦
    (congrArg₂ (· + ·) (hh k l x hx D hD) (hh' k l x hx D hD)).trans (add_zero 0)

variable {ι'' : Type u} [Fintype ι''] {M'' : ι'' → Type v} [∀ C, AddCommGroup (M'' C)]
  [∀ C, Module R (M'' C)] {B'' : BottChainData R ι'' M''} {S'' : ∀ C, ℤ → Submodule R (M'' C)}
  {hboundary'' : ∀ C j, ∀ x ∈ S'' C j, B''.boundary C x ∈ S'' C (j - 1)}
  {hpushforward'' : ∀ C D j, ∀ x ∈ S'' C j,
    B''.pushforward C D x ∈ S'' D (j + bottDegreeShift B''.rank C D)}
  {v'' : ι'' → ℝ}

/-- A homotopy carrying the sublevel `b` into `b'`, followed by a chain map carrying `b'` into
`b''`, carries `b` into `b''`. -/
theorem HomotopyMapsSublevel.compRight
    {φ ψ : B.chainComplex hboundary hpushforward ⟶ B'.chainComplex hboundary' hpushforward'}
    {h : Homotopy φ ψ}
    {χ : B'.chainComplex hboundary' hpushforward' ⟶ B''.chainComplex hboundary'' hpushforward''}
    {b b' b'' : ℝ} (hh : HomotopyMapsSublevel v v' h b b') (hχ : MapsSublevel v' v'' χ b' b'') :
    HomotopyMapsSublevel v v'' (h.compRight χ) b b'' :=
  fun k l x hx ↦ hχ l ((h.hom k l).hom x) (hh k l x hx)

/-- A chain map carrying the sublevel `b` into `b'`, followed by a homotopy carrying `b'` into
`b''`, carries `b` into `b''`. -/
theorem HomotopyMapsSublevel.compLeft
    {φ ψ : B'.chainComplex hboundary' hpushforward' ⟶ B''.chainComplex hboundary'' hpushforward''}
    {h : Homotopy φ ψ}
    {χ : B.chainComplex hboundary hpushforward ⟶ B'.chainComplex hboundary' hpushforward'}
    {b b' b'' : ℝ} (hh : HomotopyMapsSublevel v' v'' h b' b'') (hχ : MapsSublevel v v' χ b b') :
    HomotopyMapsSublevel v v'' (h.compLeft χ) b b'' :=
  fun k l x hx ↦ hh k l ((χ.f k).hom x) (hχ k x hx)

end HomotopyMapsSublevel

/-! ### The induced maps of sublevels and bands -/

section Sublevel

variable {v : ι → ℝ} (hv : ∀ C D, v C ≤ v D → B.pushforward C D = 0)
  {v' : ι' → ℝ} (hv' : ∀ C D, v' C ≤ v' D → B'.pushforward C D = 0)
  (φ : B.chainComplex hboundary hpushforward ⟶ B'.chainComplex hboundary' hpushforward')

/-- The image under a morphism `f` of terms of Bott complexes of a chain of the sublevel `b` lies
in the sublevel `b'`, when `f` carries the chains of the first into chains of the second. -/
private theorem sublevelHom_mem {k l : ℤ}
    (f : (B.chainComplex hboundary hpushforward).X k ⟶
      (B'.chainComplex hboundary' hpushforward').X l) {b b' : ℝ}
    (hf : ∀ x : B.totalDegree S k, (∀ C, b < v C → x.val C = 0) →
      ∀ D, b' < v' D → (f.hom x : B'.totalDegree S' l).val D = 0)
    (x : (B.restrict (fun C ↦ v C ∈ Iic b)
      (B.pushforward_comp_pushforward_eq_zero_of_ordConnected v hv _)).totalDegree
        (restrictGrading (fun C ↦ v C ∈ Iic b) S) k) :
    (f.hom (Submodule.inclusion (B.restrict_totalDegree_le_totalDegree _ _ k) x) :
        B'.totalDegree S' l).val ∈
      (B'.restrict (fun C ↦ v' C ∈ Iic b')
        (B'.pushforward_comp_pushforward_eq_zero_of_ordConnected v' hv' _)).totalDegree
          (restrictGrading (fun C ↦ v' C ∈ Iic b') S') l :=
  (B'.mem_restrict_totalDegree_iff _ _).2 ⟨(f.hom _).property, fun D hD ↦ hf _
    (fun _ hC ↦ B.apply_eq_zero_of_mem_restrict_totalDegree _ _ x.property
      fun h ↦ (not_le.2 hC) (mem_Iic.1 h)) D (not_le.1 hD)⟩

/-- The restriction to the sublevels `b` and `b'` of a morphism `f` of terms of Bott complexes
carrying the chains of the first into chains of the second. -/
private noncomputable def sublevelHomF {k l : ℤ}
    (f : (B.chainComplex hboundary hpushforward).X k ⟶
      (B'.chainComplex hboundary' hpushforward').X l) {b b' : ℝ}
    (hf : ∀ x : B.totalDegree S k, (∀ C, b < v C → x.val C = 0) →
      ∀ D, b' < v' D → (f.hom x : B'.totalDegree S' l).val D = 0) :
    (B.complexOn v hv hboundary hpushforward (Iic b)).X k ⟶
      (B'.complexOn v' hv' hboundary' hpushforward' (Iic b')).X l :=
  ModuleCat.ofHom (LinearMap.codRestrict _
    ((B'.totalDegree S' l).subtype ∘ₗ f.hom ∘ₗ
      Submodule.inclusion (B.restrict_totalDegree_le_totalDegree _ _ k))
    (sublevelHom_mem hv hv' f hf))

private theorem sublevelHomF_comp {k l : ℤ}
    (f : (B.chainComplex hboundary hpushforward).X k ⟶
      (B'.chainComplex hboundary' hpushforward').X l) {b b' : ℝ}
    (hf : ∀ x : B.totalDegree S k, (∀ C, b < v C → x.val C = 0) →
      ∀ D, b' < v' D → (f.hom x : B'.totalDegree S' l).val D = 0) :
    sublevelHomF hv hv' f hf ≫
        (B'.chainComplexOnι _ _ hboundary' hpushforward' fun _ _ hC hD ↦
          B'.pushforward_eq_zero_of_mem_Iic_of_notMem_Iic v' hv' hC hD).f l =
      (B.chainComplexOnι _ _ hboundary hpushforward fun _ _ hC hD ↦
          B.pushforward_eq_zero_of_mem_Iic_of_notMem_Iic v hv hC hD).f k ≫ f := by
  ext x : 2
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]
  -- The chains `x` are elements of the terms of `complexOn`, which are the total-degree pieces
  -- only up to unfolding, so the inclusions are rewritten through `Eq.trans`.
  refine (chainComplexOnι_f_apply B' _ _ hboundary' hpushforward' _ l _).trans (Eq.trans ?_
    (congrArg f.hom (chainComplexOnι_f_apply B _ _ hboundary hpushforward _ k x).symm))
  exact Subtype.ext (rfl)

/-- **The chain map of sublevels induced by `φ`.** A chain map `φ` carrying the sublevel `b` into
the sublevel `b'` restricts to a chain map from the Bott complex of the components with value at
most `b` to that of the components with value at most `b'`. -/
noncomputable def sublevelMap {b b' : ℝ} (hφ : MapsSublevel v v' φ b b') :
    B.complexOn v hv hboundary hpushforward (Iic b) ⟶
      B'.complexOn v' hv' hboundary' hpushforward' (Iic b') where
  f k := sublevelHomF hv hv' (φ.f k) (hφ k)
  comm' i j _ := by
    -- the inclusion of the sublevel `b'` into the Bott complex of `B'` is a monomorphism, through
    -- which both composites factor
    rw [← cancel_mono ((B'.chainComplexOnι _ _ hboundary' hpushforward' fun _ _ hC hD ↦
      B'.pushforward_eq_zero_of_mem_Iic_of_notMem_Iic v' hv' hC hD).f j)]
    have h₁ := (B'.chainComplexOnι (fun C ↦ v' C ∈ Iic b')
      (B'.pushforward_comp_pushforward_eq_zero_of_ordConnected v' hv' _) hboundary' hpushforward'
      fun _ _ hC hD ↦
      B'.pushforward_eq_zero_of_mem_Iic_of_notMem_Iic v' hv' hC hD).comm i j
    have h₂ := (B.chainComplexOnι (fun C ↦ v C ∈ Iic b)
      (B.pushforward_comp_pushforward_eq_zero_of_ordConnected v hv _) hboundary hpushforward
      fun _ _ hC hD ↦
      B.pushforward_eq_zero_of_mem_Iic_of_notMem_Iic v hv hC hD).comm i j
    rw [Category.assoc, Category.assoc, ← h₁, reassoc_of% sublevelHomF_comp, φ.comm,
      reassoc_of% h₂, sublevelHomF_comp]

/-- **The chain map of sublevels is the restriction of `φ`**: followed by the inclusion of the
sublevel `b'` into the Bott complex of `B'`, it is the inclusion of the sublevel `b` followed by
`φ`. -/
@[reassoc (attr := simp)]
theorem sublevelMap_comp_chainComplexOnι {b b' : ℝ} (hφ : MapsSublevel v v' φ b b') :
    sublevelMap hv hv' φ hφ ≫
        B'.chainComplexOnι _ _ hboundary' hpushforward' (fun _ _ hC hD ↦
          B'.pushforward_eq_zero_of_mem_Iic_of_notMem_Iic v' hv' hC hD) =
      B.chainComplexOnι _ _ hboundary hpushforward (fun _ _ hC hD ↦
          B.pushforward_eq_zero_of_mem_Iic_of_notMem_Iic v hv hC hD) ≫ φ :=
  Hom.ext (funext fun k ↦ sublevelHomF_comp hv hv' (φ.f k) (hφ k))

/-- The chain map of sublevels sends a chain of the sublevel `b` to its image under `φ`. -/
@[simp]
theorem sublevelMap_f_apply_coe {b b' : ℝ} (hφ : MapsSublevel v v' φ b b') (k : ℤ)
    (x : (B.restrict (fun C ↦ v C ∈ Iic b)
      (B.pushforward_comp_pushforward_eq_zero_of_ordConnected v hv _)).totalDegree
        (restrictGrading (fun C ↦ v C ∈ Iic b) S) k) :
    (((sublevelMap hv hv' φ hφ).f k).hom x :
        (B'.restrict (fun C ↦ v' C ∈ Iic b')
          (B'.pushforward_comp_pushforward_eq_zero_of_ordConnected v' hv' _)).totalDegree
            (restrictGrading (fun C ↦ v' C ∈ Iic b') S') k).val =
      ((φ.f k).hom (Submodule.inclusion (B.restrict_totalDegree_le_totalDegree _ _ k) x) :
        B'.totalDegree S' k).val :=
  (rfl)

/-- The components of the chain map of bands induced by `φ`. -/
private noncomputable def bandMapF (b₀ b₁ b₀' b₁' : ℝ) (k : ℤ) :
    (B.complexOn v hv hboundary hpushforward (Ioc b₀ b₁)).X k ⟶
      (B'.complexOn v' hv' hboundary' hpushforward' (Ioc b₀' b₁')).X k :=
  ModuleCat.ofHom (LinearMap.codRestrict _
    (restrictProj R (fun C ↦ v' C ∈ Ioc b₀' b₁') ∘ₗ (B'.totalDegree S' k).subtype ∘ₗ
      (φ.f k).hom ∘ₗ Submodule.inclusion (B.restrict_totalDegree_le_totalDegree _ _ k))
    fun x ↦ B'.restrictProj_mem_restrict_totalDegree _ _
      ((φ.f k).hom (Submodule.inclusion _ x)).property)

/-- **The parts on a band of two chains which differ below the band.** If `φ` carries the sublevel
`b₀` into the sublevel `b₀'`, and the chain `y` is the part on the band `Ioc b₀ b₁` of a chain `x`
of the sublevel `b₁`, then `φ x` and `φ y` have the same part on the band `Ioc b₀' b₁'`: the
difference `x - y` lies in the sublevel `b₀`. -/
private theorem restrictProj_φ_eq {b₀ b₁ b₀' b₁' : ℝ} (hφ₀ : MapsSublevel v v' φ b₀ b₀') {k : ℤ}
    (x y : B.totalDegree S k) (hx : ∀ C, b₁ < v C → x.val C = 0)
    (hy : y.val = restrictProj R (fun C ↦ v C ∈ Ioc b₀ b₁) x.val) :
    restrictProj R (fun D ↦ v' D ∈ Ioc b₀' b₁') ((φ.f k).hom y : B'.totalDegree S' k).val =
      restrictProj R (fun D ↦ v' D ∈ Ioc b₀' b₁') ((φ.f k).hom x : B'.totalDegree S' k).val := by
  have h := hφ₀ k (x - y) fun C hC ↦ by
    rw [Submodule.coe_sub, Pi.sub_apply, hy, restrictProj_apply]
    by_cases hC₁ : v C ≤ b₁
    · simp [hC, hC₁]
    · simp [hC₁, hx C (not_le.1 hC₁)]
  funext D
  simp only [restrictProj_apply]
  split_ifs with hD
  · -- the linearity of `φ` in degree `k`, stated on the chains of total degree `k`
    -- the difference is taken in the term of degree `k` of the Bott complex of `B'`, whose
    -- subtraction is that of the chains of total degree `k`
    have hD : ((φ.f k).hom x : B'.totalDegree S' k).val D -
        ((φ.f k).hom y : B'.totalDegree S' k).val D = 0 :=
      (congrArg (fun w : B'.totalDegree S' k ↦ w.val D)
        ((φ.f k).hom.map_sub x y)).symm.trans (h D hD.1)
    rw [sub_eq_zero] at hD
    exact hD.symm
  · rfl

/-- On components, restricting a chain of the sublevel `b₁` to the band `Ioc b₀ b₁` and then
applying the band map gives the part on the band `Ioc b₀' b₁'` of the image of the chain under
`φ`. -/
private theorem bandSequence_g_f_comp_bandMapF {b₀ b₁ b₀' b₁' : ℝ} (hb : b₀ ≤ b₁) (hb' : b₀' ≤ b₁')
    (hφ₀ : MapsSublevel v v' φ b₀ b₀') (hφ₁ : MapsSublevel v v' φ b₁ b₁') (k : ℤ) :
    (B.bandSequence v hv hboundary hpushforward hb).g.f k ≫ bandMapF hv hv' φ b₀ b₁ b₀' b₁' k =
      (sublevelMap hv hv' φ hφ₁).f k ≫
        (B'.bandSequence v' hv' hboundary' hpushforward' hb').g.f k := by
  ext x : 2
  refine Subtype.ext ?_
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]
  -- The chains are elements of the terms of `complexOn`, which are the total-degree pieces only
  -- up to unfolding, so the restrictions are rewritten through `Eq.trans`.
  refine Eq.trans ?_ (chainComplexOnRestriction_f_apply_coe B' _ _ hboundary' hpushforward' _ _
    _ k _).symm
  exact restrictProj_φ_eq φ hφ₀ _ _ (fun C hC ↦ B.apply_eq_zero_of_mem_restrict_totalDegree _ _
    x.property fun h ↦ (not_le.2 hC) (mem_Iic.1 h))
    (chainComplexOnRestriction_f_apply_coe B _ _ hboundary hpushforward _ _ _ k x)

/-- **The chain map of bands induced by `φ`.** If `φ` carries the sublevel `b₀` into the sublevel
`b₀'` and the sublevel `b₁` into the sublevel `b₁'`, then sending a chain `x` of the band
`Ioc b₀ b₁` to the part on the band `Ioc b₀' b₁'` of `φ x` is a chain map of the Bott complexes of
the bands. -/
noncomputable def bandMap {b₀ b₁ b₀' b₁' : ℝ} (hb : b₀ ≤ b₁) (hb' : b₀' ≤ b₁')
    (hφ₀ : MapsSublevel v v' φ b₀ b₀') (hφ₁ : MapsSublevel v v' φ b₁ b₁') :
    B.complexOn v hv hboundary hpushforward (Ioc b₀ b₁) ⟶
      B'.complexOn v' hv' hboundary' hpushforward' (Ioc b₀' b₁') where
  f := bandMapF hv hv' φ b₀ b₁ b₀' b₁'
  comm' i j _ := by
    -- The restriction from the sublevel `b₁` to the band is an epimorphism, and composed with it
    -- both sides become the chain map of sublevels followed by the restriction to the band
    -- `Ioc b₀' b₁'`, which is a chain map.
    rw [← cancel_epi ((B.bandSequence v hv hboundary hpushforward hb).g.f i),
      reassoc_of% (bandSequence_g_f_comp_bandMapF hv hv' φ hb hb' hφ₀ hφ₁ i),
      (B'.bandSequence v' hv' hboundary' hpushforward' hb').g.comm i j,
      (sublevelMap hv hv' φ hφ₁).comm_assoc i j,
      (B.bandSequence v hv hboundary hpushforward hb).g.comm_assoc i j,
      bandSequence_g_f_comp_bandMapF hv hv' φ hb hb' hφ₀ hφ₁ j]

/-- The chain map of bands sends a chain `x` of the band `Ioc b₀ b₁` to the part of `φ x` on the
band `Ioc b₀' b₁'`. -/
@[simp]
theorem bandMap_f_apply_coe {b₀ b₁ b₀' b₁' : ℝ} (hb : b₀ ≤ b₁) (hb' : b₀' ≤ b₁')
    (hφ₀ : MapsSublevel v v' φ b₀ b₀') (hφ₁ : MapsSublevel v v' φ b₁ b₁') (k : ℤ)
    (x : (B.restrict (fun C ↦ v C ∈ Ioc b₀ b₁)
      (B.pushforward_comp_pushforward_eq_zero_of_ordConnected v hv _)).totalDegree
        (restrictGrading (fun C ↦ v C ∈ Ioc b₀ b₁) S) k) :
    (((bandMap hv hv' φ hb hb' hφ₀ hφ₁).f k).hom x :
        (B'.restrict (fun C ↦ v' C ∈ Ioc b₀' b₁')
          (B'.pushforward_comp_pushforward_eq_zero_of_ordConnected v' hv' _)).totalDegree
            (restrictGrading (fun C ↦ v' C ∈ Ioc b₀' b₁') S') k).val =
      restrictProj R (fun C ↦ v' C ∈ Ioc b₀' b₁')
        ((φ.f k).hom (Submodule.inclusion (B.restrict_totalDegree_le_totalDegree _ _ k) x) :
          B'.totalDegree S' k).val :=
  (rfl)

/-- **The band map is compatible with the restrictions to the bands**: restricting a chain of the
sublevel `b₁` to the band `Ioc b₀ b₁` and applying the band map is applying the chain map of
sublevels and restricting to the band `Ioc b₀' b₁'`. -/
@[reassoc]
theorem bandSequence_g_comp_bandMap {b₀ b₁ b₀' b₁' : ℝ} (hb : b₀ ≤ b₁) (hb' : b₀' ≤ b₁')
    (hφ₀ : MapsSublevel v v' φ b₀ b₀') (hφ₁ : MapsSublevel v v' φ b₁ b₁') :
    (B.bandSequence v hv hboundary hpushforward hb).g ≫ bandMap hv hv' φ hb hb' hφ₀ hφ₁ =
      sublevelMap hv hv' φ hφ₁ ≫ (B'.bandSequence v' hv' hboundary' hpushforward' hb').g :=
  Hom.ext (funext (bandSequence_g_f_comp_bandMapF hv hv' φ hb hb' hφ₀ hφ₁))

end Sublevel

/-! ### The morphism of critical-value spectral sequences -/

section SpectralSequence

variable {v : ι → ℝ} (hv : ∀ C D, v C ≤ v D → B.pushforward C D = 0)
  {v' : ι' → ℝ} (hv' : ∀ C D, v' C ≤ v' D → B'.pushforward C D = 0)
  (φ : B.chainComplex hboundary hpushforward ⟶ B'.chainComplex hboundary' hpushforward')
  {a a' : ℤ → ℝ}

/-- **The chain map of sublevels on the filtrations**: regraded as cochain complexes, the chain
map of sublevels followed by the inclusion of the sublevel `b'` into the Bott complex of `B'` is the
inclusion of the sublevel `b` followed by `φ`. -/
@[reassoc]
theorem restrictionMap_sublevelMap_comp_filtrationι {b b' : ℝ} (hφ : MapsSublevel v v' φ b b') :
    restrictionMap (sublevelMap hv hv' φ hφ) ComplexShape.embeddingUpIntDownInt ≫
        B'.filtrationι v' hv' hboundary' hpushforward' b' =
      B.filtrationι v hv hboundary hpushforward b ≫
        restrictionMap φ ComplexShape.embeddingUpIntDownInt := by
  rw [filtrationι_def, filtrationι_def, ← restrictionMap_comp, ← restrictionMap_comp,
    sublevelMap_comp_chainComplexOnι]

/-- **A chain map respecting the sublevels respects the critical-value filtrations**: if `φ`
carries each sublevel `a q` into the sublevel `a' q`, it carries each stage of the critical-value
filtration for the cut values `a` into the same stage of that for the cut values `a'`. -/
theorem factors_filtration (hφ : ∀ q, MapsSublevel v v' φ (a q) (a' q)) (q : ℤ) :
    (B'.filtration v' hv' hboundary' hpushforward' a' q).Factors
      ((B.filtration v hv hboundary hpushforward a q).arrow ≫
        restrictionMap φ ComplexShape.embeddingUpIntDownInt) := by
  rw [filtration_eq_mk, filtration_eq_mk, Subobject.mk_factors_iff]
  exact ⟨(Subobject.underlyingIso _).hom ≫
    restrictionMap (sublevelMap hv hv' φ (hφ q)) ComplexShape.embeddingUpIntDownInt,
    (Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) (restrictionMap_sublevelMap_comp_filtrationι hv hv' φ (hφ q))).trans <|
        Subobject.underlyingIso_hom_comp_eq_mk_assoc _ _⟩

variable (ha : Monotone a) (ha' : Monotone a')

/-- **The morphism of critical-value filtrations induced by `φ`**, for a chain map carrying each
sublevel `a q` into the sublevel `a' q`. -/
noncomputable def filtrationMap (hφ : ∀ q, MapsSublevel v v' φ (a q) (a' q)) :
    CochainComplex.filtrationFunctor _ (B.monotone_filtration v hv hboundary hpushforward ha) ⟶
      CochainComplex.filtrationFunctor _
        (B'.monotone_filtration v' hv' hboundary' hpushforward' ha') :=
  CochainComplex.filtrationFunctorMap _ _ _ (factors_filtration hv hv' φ hφ)

/-- The morphism of filtrations induced by `φ` is the morphism of filtration functors of the
regraded chain map `φ`. -/
theorem filtrationMap_def (hφ : ∀ q, MapsSublevel v v' φ (a q) (a' q)) :
    filtrationMap hv hv' φ ha ha' hφ =
      CochainComplex.filtrationFunctorMap _ _ _ (factors_filtration hv hv' φ hφ) :=
  (rfl)

/-- **On the stage `a q`**, identified with the sublevel complex, the morphism of filtrations is
the chain map of sublevels induced by `φ`. -/
@[reassoc]
theorem filtrationMap_app_comp_stageIso_hom (hφ : ∀ q, MapsSublevel v v' φ (a q) (a' q))
    (q : ℤ) :
    (filtrationMap hv hv' φ ha ha' hφ).app q ≫
        (B'.stageIso v' hv' hboundary' hpushforward' ha' q).hom =
      (B.stageIso v hv hboundary hpushforward ha q).hom ≫
        restrictionMap (sublevelMap hv hv' φ (hφ q)) ComplexShape.embeddingUpIntDownInt := by
  refine (cancel_mono (B'.filtrationι v' hv' hboundary' hpushforward' (a' q))).1 ?_
  rw [Category.assoc, CochainComplex.filtrationFunctorObjIsoOfEqMk_hom_comp, Category.assoc,
    restrictionMap_sublevelMap_comp_filtrationι,
    CochainComplex.filtrationFunctorObjIsoOfEqMk_hom_comp_assoc]
  exact (CochainComplex.filtrationFunctorMap_app_comp _ _ _).trans (Category.assoc _ _ _).symm

/-- The identity induces the identity of the critical-value filtration. -/
@[simp]
theorem filtrationMap_id (h : ∀ q, MapsSublevel v v (𝟙 (B.chainComplex hboundary hpushforward))
    (a q) (a q)) :
    filtrationMap hv hv (𝟙 _) ha ha h = 𝟙 _ := by
  rw [filtrationMap, CochainComplex.filtrationFunctorMap_congr (f' := 𝟙 _) (restrictionMap_id _ _),
    CochainComplex.filtrationFunctorMap_id]

variable {ι'' : Type u} [Fintype ι''] {M'' : ι'' → Type v} [∀ C, AddCommGroup (M'' C)]
  [∀ C, Module R (M'' C)] {B'' : BottChainData R ι'' M''} {S'' : ∀ C, ℤ → Submodule R (M'' C)}
  {hboundary'' : ∀ C j, ∀ x ∈ S'' C j, B''.boundary C x ∈ S'' C (j - 1)}
  {hpushforward'' : ∀ C D j, ∀ x ∈ S'' C j,
    B''.pushforward C D x ∈ S'' D (j + bottDegreeShift B''.rank C D)}
  {v'' : ι'' → ℝ} (hv'' : ∀ C D, v'' C ≤ v'' D → B''.pushforward C D = 0) {a'' : ℤ → ℝ}
  (ha'' : Monotone a'')

/-- A composite of chain maps respecting the sublevels induces the composite of the morphisms of
critical-value filtrations. -/
@[reassoc]
theorem filtrationMap_comp
    (ψ : B'.chainComplex hboundary' hpushforward' ⟶ B''.chainComplex hboundary'' hpushforward'')
    (hφ : ∀ q, MapsSublevel v v' φ (a q) (a' q)) (hψ : ∀ q, MapsSublevel v' v'' ψ (a' q) (a'' q))
    (hφψ : ∀ q, MapsSublevel v v'' (φ ≫ ψ) (a q) (a'' q)) :
    filtrationMap hv hv'' (φ ≫ ψ) ha ha'' hφψ =
      filtrationMap hv hv' φ ha ha' hφ ≫ filtrationMap hv' hv'' ψ ha' ha'' hψ := by
  rw [filtrationMap, CochainComplex.filtrationFunctorMap_congr
    (f' := restrictionMap φ _ ≫ restrictionMap ψ _) (restrictionMap_comp ..),
    CochainComplex.filtrationFunctorMap_comp _ _ (factors_filtration hv hv' φ hφ)
      (factors_filtration hv' hv'' ψ hψ), filtrationMap_def, filtrationMap_def]

/-- **The morphism of critical-value spectral sequences induced by `φ`**, for a chain map of Bott
complexes carrying each sublevel `a q` into the sublevel `a' q`. -/
noncomputable def spectralSequenceMap (hφ : ∀ q, MapsSublevel v v' φ (a q) (a' q)) :
    B.spectralSequence v hv hboundary hpushforward ha ⟶
      B'.spectralSequence v' hv' hboundary' hpushforward' ha' :=
  Abelian.SpectralObject.spectralSequenceMap Abelian.SpectralObject.coreE₂Cohomological
    (CochainComplex.spectralObjectMap (filtrationMap hv hv' φ ha ha' hφ))

/-- The morphism of spectral sequences induced by `φ` is that of the morphism of spectral objects
of the morphism of filtrations. -/
theorem spectralSequenceMap_def (hφ : ∀ q, MapsSublevel v v' φ (a q) (a' q)) :
    spectralSequenceMap hv hv' φ ha ha' hφ =
      Abelian.SpectralObject.spectralSequenceMap Abelian.SpectralObject.coreE₂Cohomological
        (CochainComplex.spectralObjectMap (filtrationMap hv hv' φ ha ha' hφ)) :=
  (rfl)

/-- The identity induces the identity of the critical-value spectral sequence. -/
@[simp]
theorem spectralSequenceMap_id
    (h : ∀ q, MapsSublevel v v (𝟙 (B.chainComplex hboundary hpushforward)) (a q) (a q)) :
    spectralSequenceMap hv hv (𝟙 _) ha ha h = 𝟙 _ := by
  rw [spectralSequenceMap_def, filtrationMap_id, CochainComplex.spectralObjectMap_id,
    Abelian.SpectralObject.spectralSequenceMap_id]

/-- A composite of chain maps respecting the sublevels induces the composite of the morphisms of
critical-value spectral sequences. -/
@[reassoc]
theorem spectralSequenceMap_comp
    (ψ : B'.chainComplex hboundary' hpushforward' ⟶ B''.chainComplex hboundary'' hpushforward'')
    (hφ : ∀ q, MapsSublevel v v' φ (a q) (a' q)) (hψ : ∀ q, MapsSublevel v' v'' ψ (a' q) (a'' q))
    (hφψ : ∀ q, MapsSublevel v v'' (φ ≫ ψ) (a q) (a'' q)) :
    spectralSequenceMap hv hv'' (φ ≫ ψ) ha ha'' hφψ =
      spectralSequenceMap hv hv' φ ha ha' hφ ≫ spectralSequenceMap hv' hv'' ψ ha' ha'' hψ := by
  rw [spectralSequenceMap_def, spectralSequenceMap_def, spectralSequenceMap_def,
    filtrationMap_comp hv hv' φ ha ha' hv'' ha'' ψ hφ hψ hφψ, CochainComplex.spectralObjectMap_comp,
    Abelian.SpectralObject.spectralSequenceMap_comp]

/-- On the quotient of the stage `a j` by the stage `a i`, identified with the Bott complex of the
band `Ioc (a i) (a j)`, the morphism of filtrations is the chain map of bands induced by `φ`. -/
private theorem cokernelMap_comp_filtrationCokernelIsoOfLE_hom
    (hφ : ∀ q, MapsSublevel v v' φ (a q) (a' q)) {i j : ℤ} (hij : i ≤ j) :
    cokernel.map _ _ _ _ ((filtrationMap hv hv' φ ha ha' hφ).naturality (eIntHomOfLE hij)).symm ≫
        (B'.filtrationCokernelIsoOfLE v' hv' hboundary' hpushforward' ha' hij).hom =
      (B.filtrationCokernelIsoOfLE v hv hboundary hpushforward ha hij).hom ≫
        restrictionMap (bandMap hv hv' φ (ha hij) (ha' hij) (hφ i) (hφ j))
          ComplexShape.embeddingUpIntDownInt := by
  refine (cancel_epi (cokernel.π _)).1 ?_
  rw [cokernel.map, cokernel.π_desc_assoc, Category.assoc, π_filtrationCokernelIsoOfLE_hom,
    π_filtrationCokernelIsoOfLE_hom_assoc, filtrationMap_app_comp_stageIso_hom_assoc,
    ← restrictionMap_comp, ← restrictionMap_comp, bandSequence_g_comp_bandMap]

/-- **The morphism of critical-value spectral sequences on the first page.** Under the
identifications of the first pages with the homology of the bands
(`TauCeti.BottChainData.spectralSequenceFirstPageXIso`), the morphism of spectral sequences
induced by `φ` is, at `(p, q)` with `p + q = -n`, the map in homology in total degree `n` of the
chain map of bands `Ioc (a q) (a (q + 1)) ⟶ Ioc (a' q) (a' (q + 1))` induced by `φ`. -/
@[reassoc]
theorem spectralSequenceFirstPageXIso_hom_naturality (hφ : ∀ q, MapsSublevel v v' φ (a q) (a' q))
    (pq : ℤ × ℤ) (n : ℤ) (hn : pq.1 + pq.2 = -n) :
    ((spectralSequenceMap hv hv' φ ha ha' hφ).hom 2 le_rfl).f pq ≫
        (B'.spectralSequenceFirstPageXIso v' hv' hboundary' hpushforward' ha' pq n hn).hom =
      (B.spectralSequenceFirstPageXIso v hv hboundary hpushforward ha pq n hn).hom ≫
        homologyMap (bandMap hv hv' φ (ha (Int.le_add_one le_rfl)) (ha' (Int.le_add_one le_rfl))
          (hφ pq.2) (hφ (pq.2 + 1))) n := by
  rw [spectralSequenceFirstPageXIso_def, spectralSequenceFirstPageXIso_def, Iso.trans_hom,
    Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, spectralSequenceMap_def,
    CochainComplex.spectralSequenceFirstPageXIsoCokernel_hom_naturality_assoc, Category.assoc]
  congr 1
  rw [Functor.mapIso_hom, Functor.mapIso_hom, homologyFunctor_map, homologyFunctor_map,
    ← homologyMap_comp_assoc, cokernelMap_comp_filtrationCokernelIsoOfLE_hom,
    homologyMap_comp_assoc, restrictionHomologyIso_hom_naturality, Category.assoc]

open CochainComplex in
/-- **The morphism of critical-value spectral sequences on the abutment.** Under the
identifications of the abutments with the homology of the Bott complexes
(`TauCeti.BottChainData.filtrationAbutmentIso`), the morphism of spectral objects induced by `φ` is
the map in homology of `φ`. -/
@[reassoc]
theorem filtrationAbutmentIso_hom_naturality (hφ : ∀ q, MapsSublevel v v' φ (a q) (a' q))
    (n : ℤ) :
    ((CochainComplex.spectralObjectMap (filtrationMap hv hv' φ ha ha' hφ)).hom (-n)).app
        (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≫
        (B'.filtrationAbutmentIso v' hv' hboundary' hpushforward' ha' n).hom =
      (B.filtrationAbutmentIso v hv hboundary hpushforward ha n).hom ≫ homologyMap φ n := by
  rw [filtrationAbutmentIso_def, filtrationAbutmentIso_def, Iso.trans_hom, Iso.trans_hom,
    filtrationMap_def,
    spectralObjectMap_filtrationFunctorMap_hom_app_comp_filtrationAbutmentIso_hom_assoc,
    restrictionHomologyIso_hom_naturality, Category.assoc]

/-- **The morphism of critical-value spectral sequences on the first page, for zero boundaries.**
For Bott data with zero boundaries and bands `Ioc (a q) (a (q + 1))`, `Ioc (a' q) (a' (q + 1))`
of a single critical value, under the identifications of the first pages with the chains of the
bands (`TauCeti.BottChainData.spectralSequenceFirstPageXIsoX`), the morphism of spectral sequences
induced by `φ` is the chain map of bands induced by `φ`. -/
@[reassoc]
theorem spectralSequenceFirstPageXIsoX_hom_naturality (hB : ∀ C, B.boundary C = 0)
    (hB' : ∀ C, B'.boundary C = 0) (hφ : ∀ q, MapsSublevel v v' φ (a q) (a' q)) (pq : ℤ × ℤ)
    (n : ℤ) (hn : pq.1 + pq.2 = -n)
    (hband : ∀ C D, v C ∈ Ioc (a pq.2) (a (pq.2 + 1)) → v D ∈ Ioc (a pq.2) (a (pq.2 + 1)) →
      v C = v D)
    (hband' : ∀ C D, v' C ∈ Ioc (a' pq.2) (a' (pq.2 + 1)) →
      v' D ∈ Ioc (a' pq.2) (a' (pq.2 + 1)) → v' C = v' D) :
    ((spectralSequenceMap hv hv' φ ha ha' hφ).hom 2 le_rfl).f pq ≫
        (B'.spectralSequenceFirstPageXIsoX v' hv' hboundary' hpushforward' ha' hB' pq n hn
          hband').hom =
      (B.spectralSequenceFirstPageXIsoX v hv hboundary hpushforward ha hB pq n hn hband).hom ≫
        (bandMap hv hv' φ (ha (Int.le_add_one le_rfl)) (ha' (Int.le_add_one le_rfl)) (hφ pq.2)
          (hφ (pq.2 + 1))).f n := by
  rw [spectralSequenceFirstPageXIsoX_def, spectralSequenceFirstPageXIsoX_def, Iso.trans_hom,
    Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, spectralSequenceFirstPageXIso_hom_naturality_assoc,
    Category.assoc]
  congr 1
  rw [Iso.comp_inv_eq, Category.assoc, XIsoHomologyOfDEqZero_hom_naturality
    (hK₁ := B.complexOn_d_eq_zero v hv hboundary hpushforward hB _ hband _ _)
    (hK₂ := B.complexOn_d_eq_zero v hv hboundary hpushforward hB _ hband _ _),
    Iso.inv_hom_id_assoc]

/-- **The comparison theorem on the first page.** If for every `q` the chain map of bands
`Ioc (a q) (a (q + 1)) ⟶ Ioc (a' q) (a' (q + 1))` induced by `φ` gives isomorphisms in homology,
then the morphism of critical-value spectral sequences induced by `φ` is an isomorphism, so in
particular an isomorphism on every object of every page. -/
theorem isIso_spectralSequenceMap (hφ : ∀ q, MapsSublevel v v' φ (a q) (a' q))
    (h : ∀ q n, IsIso (homologyMap (bandMap hv hv' φ (ha (Int.le_add_one le_rfl))
      (ha' (Int.le_add_one le_rfl)) (hφ q) (hφ (q + 1))) n)) :
    IsIso (spectralSequenceMap hv hv' φ ha ha' hφ) := by
  refine SpectralSequence.Hom.isIso_of_isIso_hom_f (spectralSequenceMap hv hv' φ ha ha' hφ)
    fun pq ↦ ?_
  have e := spectralSequenceFirstPageXIso_hom_naturality hv hv' φ ha ha' hφ pq (-(pq.1 + pq.2))
    (neg_neg _).symm
  rw [← Iso.eq_comp_inv] at e
  have := h pq.2 (-(pq.1 + pq.2))
  rw [e]
  infer_instance

/-- **An isomorphism of Bott complexes respecting the filtrations induces an isomorphism of
critical-value spectral sequences.** If an isomorphism `e` of Bott complexes carries each sublevel
`a q` into the sublevel `a' q` and its inverse carries each sublevel `a' q` into the sublevel
`a q`, the morphisms of spectral sequences induced by `e` and by its inverse are inverse to each
other. -/
noncomputable def spectralSequenceIso
    (e : B.chainComplex hboundary hpushforward ≅ B'.chainComplex hboundary' hpushforward')
    (he : ∀ q, MapsSublevel v v' e.hom (a q) (a' q))
    (he' : ∀ q, MapsSublevel v' v e.inv (a' q) (a q)) :
    B.spectralSequence v hv hboundary hpushforward ha ≅
      B'.spectralSequence v' hv' hboundary' hpushforward' ha' where
  hom := spectralSequenceMap hv hv' e.hom ha ha' he
  inv := spectralSequenceMap hv' hv e.inv ha' ha he'
  hom_inv_id := by
    rw [← spectralSequenceMap_comp hv hv' e.hom ha ha' hv ha e.inv he he'
      fun q ↦ (he q).comp (he' q)]
    simp only [Iso.hom_inv_id, spectralSequenceMap_id]
  inv_hom_id := by
    rw [← spectralSequenceMap_comp hv' hv e.inv ha' ha hv' ha' e.hom he' he
      fun q ↦ (he' q).comp (he q)]
    simp only [Iso.inv_hom_id, spectralSequenceMap_id]

/-- The isomorphism of spectral sequences induced by `e` is the morphism induced by `e`. -/
@[simp]
theorem spectralSequenceIso_hom
    (e : B.chainComplex hboundary hpushforward ≅ B'.chainComplex hboundary' hpushforward')
    (he : ∀ q, MapsSublevel v v' e.hom (a q) (a' q))
    (he' : ∀ q, MapsSublevel v' v e.inv (a' q) (a q)) :
    (spectralSequenceIso hv hv' ha ha' e he he').hom = spectralSequenceMap hv hv' e.hom ha ha' he :=
  (rfl)

/-- The inverse of the isomorphism of spectral sequences induced by `e` is the morphism induced by
the inverse of `e`. -/
@[simp]
theorem spectralSequenceIso_inv
    (e : B.chainComplex hboundary hpushforward ≅ B'.chainComplex hboundary' hpushforward')
    (he : ∀ q, MapsSublevel v v' e.hom (a q) (a' q))
    (he' : ∀ q, MapsSublevel v' v e.inv (a' q) (a q)) :
    (spectralSequenceIso hv hv' ha ha' e he he').inv =
      spectralSequenceMap hv' hv e.inv ha' ha he' :=
  (rfl)

end SpectralSequence

/-! ### Filtered homotopies -/

section Homotopy

variable {v : ι → ℝ} (hv : ∀ C D, v C ≤ v D → B.pushforward C D = 0)
  {v' : ι' → ℝ} (hv' : ∀ C D, v' C ≤ v' D → B'.pushforward C D = 0)
  {φ ψ : B.chainComplex hboundary hpushforward ⟶ B'.chainComplex hboundary' hpushforward'}
  {a a' : ℤ → ℝ}

/-- A homotopy carrying the sublevel `b` into the sublevel `b'`, regraded as a homotopy of cochain
complexes, restricts to the stages of the filtrations given by the two sublevels. -/
private theorem exists_comp_mk_arrow_eq (h : Homotopy φ ψ) {b b' : ℝ}
    (hh : HomotopyMapsSublevel v v' h b b') (p q : ℤ) :
    ∃ k : (Subobject.mk (B.filtrationι v hv hboundary hpushforward b) :
          CochainComplex (ModuleCat R) ℤ).X p ⟶
        (Subobject.mk (B'.filtrationι v' hv' hboundary' hpushforward' b') :
          CochainComplex (ModuleCat R) ℤ).X q,
      k ≫ (Subobject.mk (B'.filtrationι v' hv' hboundary' hpushforward' b')).arrow.f q =
        (Subobject.mk (B.filtrationι v hv hboundary hpushforward b)).arrow.f p ≫
          (h.restriction ComplexShape.embeddingUpIntDownInt).hom p q := by
  have hh' := (homotopyMapsSublevel_iff v v').1 hh (ComplexShape.embeddingUpIntDownInt.f p)
    (ComplexShape.embeddingUpIntDownInt.f q)
  -- On the sources of the inclusions of the stages, the restricted homotopy is `sublevelHomF`.
  have key : sublevelHomF hv hv' _ hh' ≫ (B'.filtrationι v' hv' hboundary' hpushforward' b').f q =
      (B.filtrationι v hv hboundary hpushforward b).f p ≫
        (h.restriction ComplexShape.embeddingUpIntDownInt).hom p q := by
    rw [filtrationι_def, filtrationι_def, restrictionMap_f, restrictionMap_f,
      Homotopy.restriction_hom]
    exact sublevelHomF_comp hv hv' _ hh'
  refine ⟨(Subobject.underlyingIso (B.filtrationι v hv hboundary hpushforward b)).hom.f p ≫
    sublevelHomF hv hv' _ hh' ≫
      (Subobject.underlyingIso (B'.filtrationι v' hv' hboundary' hpushforward' b')).inv.f q, ?_⟩
  rw [Category.assoc, Category.assoc, ← HomologicalComplex.comp_f, Subobject.underlyingIso_arrow,
    key, ← Subobject.underlyingIso_hom_comp_eq_mk, HomologicalComplex.comp_f, Category.assoc]

/-- **A homotopy raising the sublevels by `s` raises the filtrations by `s`**: if a homotopy
between chain maps of Bott complexes carries each sublevel `a q` into the sublevel `a' (q + s)`,
then, regraded as a homotopy of cochain complexes, it carries each stage `q` of the critical-value
filtration for the cut values `a` into the stage `q + s` of that for the cut values `a'`. -/
theorem isFiltered_restriction_add (h : Homotopy φ ψ) (s : ℤ)
    (hh : ∀ q, HomotopyMapsSublevel v v' h (a q) (a' (q + s))) :
    (h.restriction ComplexShape.embeddingUpIntDownInt).IsFiltered
      (B.filtration v hv hboundary hpushforward a)
      fun n ↦ B'.filtration v' hv' hboundary' hpushforward' a' (n + s) :=
  Homotopy.isFiltered_iff.2 fun n p q ↦ by
    rw [filtration_eq_mk, filtration_eq_mk]
    exact exists_comp_mk_arrow_eq hv hv' h (hh n) p q

/-- **A homotopy respecting the sublevels is filtered**: if a homotopy between chain maps of Bott
complexes carries each sublevel `a q` into the sublevel `a' q`, then, regraded as a homotopy of
cochain complexes, it carries each stage of the critical-value filtration for the cut values `a`
into the same stage of that for the cut values `a'`. -/
theorem isFiltered_restriction (h : Homotopy φ ψ)
    (hh : ∀ q, HomotopyMapsSublevel v v' h (a q) (a' q)) :
    (h.restriction ComplexShape.embeddingUpIntDownInt).IsFiltered
      (B.filtration v hv hboundary hpushforward a)
      (B'.filtration v' hv' hboundary' hpushforward' a') := by
  simpa using isFiltered_restriction_add hv hv' h 0 (by simpa using hh)

variable (ha : Monotone a) (ha' : Monotone a')

/-- **Filtered homotopic chain maps induce the same morphism of spectral objects.** If `φ` and `ψ`
carry each sublevel `a q` into the sublevel `a' q`, and so does a homotopy from `φ` to `ψ`, then
`φ` and `ψ` induce the same morphism of the spectral objects of the critical-value filtrations, in
particular the same map on the abutments. -/
theorem spectralObjectMap_filtrationMap_eq_of_homotopy (h : Homotopy φ ψ)
    (hφ : ∀ q, MapsSublevel v v' φ (a q) (a' q)) (hψ : ∀ q, MapsSublevel v v' ψ (a q) (a' q))
    (hh : ∀ q, HomotopyMapsSublevel v v' h (a q) (a' q)) :
    CochainComplex.spectralObjectMap (filtrationMap hv hv' φ ha ha' hφ) =
      CochainComplex.spectralObjectMap (filtrationMap hv hv' ψ ha ha' hψ) := by
  rw [filtrationMap_def, filtrationMap_def]
  exact CochainComplex.spectralObjectMap_filtrationFunctorMap_eq_of_homotopy _
    (isFiltered_restriction hv hv' h hh)

/-- **Filtered homotopic chain maps induce the same morphism of critical-value spectral
sequences.** If `φ` and `ψ` carry each sublevel `a q` into the sublevel `a' q`, and so does a
homotopy from `φ` to `ψ`, then `φ` and `ψ` induce the same morphism on every page. -/
theorem spectralSequenceMap_eq_of_homotopy (h : Homotopy φ ψ)
    (hφ : ∀ q, MapsSublevel v v' φ (a q) (a' q)) (hψ : ∀ q, MapsSublevel v v' ψ (a q) (a' q))
    (hh : ∀ q, HomotopyMapsSublevel v v' h (a q) (a' q)) :
    spectralSequenceMap hv hv' φ ha ha' hφ = spectralSequenceMap hv hv' ψ ha ha' hψ := by
  rw [spectralSequenceMap_def, spectralSequenceMap_def,
    spectralObjectMap_filtrationMap_eq_of_homotopy hv hv' ha ha' h hφ hψ hh]

/-- **Homotopies raising the sublevels by `s` give equal maps from page `s + 2` on.** If `φ` and
`ψ` carry each sublevel `a q` into the sublevel `a' q`, and a homotopy from `φ` to `ψ` carries each
sublevel `a q` into the sublevel `a' (q + s)`, then `φ` and `ψ` induce the same morphism on every
page `r ≥ s + 2` of the critical-value spectral sequences, that is, from `E_(s+1)` on in the
classical numbering, in which Mathlib's page `r` is `E_(r-1)`. -/
theorem spectralSequenceMap_hom_eq_of_homotopy (h : Homotopy φ ψ)
    (hφ : ∀ q, MapsSublevel v v' φ (a q) (a' q)) (hψ : ∀ q, MapsSublevel v v' ψ (a q) (a' q))
    (s : ℤ) (hh : ∀ q, HomotopyMapsSublevel v v' h (a q) (a' (q + s))) (r : ℤ) (hr : 2 ≤ r)
    (hsr : s + 2 ≤ r) :
    (spectralSequenceMap hv hv' φ ha ha' hφ).hom r hr =
      (spectralSequenceMap hv hv' ψ ha ha' hψ).hom r hr := by
  rw [spectralSequenceMap_def, spectralSequenceMap_def, filtrationMap_def, filtrationMap_def]
  exact CochainComplex.spectralSequenceMap_filtrationFunctorMap_hom_eq_of_homotopy _ s
    (isFiltered_restriction_add hv hv' h s hh) r hr hsr

/-- **A composite homotopic to the identity through a homotopy raising the sublevels by `s`
induces the identity from page `s + 2` on.** If `φ` carries each sublevel `a q` into the sublevel
`a' q`, `ψ` carries each `a' q` into `a q`, and a homotopy from `φ ≫ ψ` to the identity carries
each sublevel `a q` into the sublevel `a (q + s)`, then the morphisms induced by `φ` and `ψ`
compose to the identity on every page `r ≥ s + 2` of the critical-value spectral sequence. -/
theorem spectralSequenceMap_comp_hom_eq_id_of_homotopy
    {ψ : B'.chainComplex hboundary' hpushforward' ⟶ B.chainComplex hboundary hpushforward}
    (hφ : ∀ q, MapsSublevel v v' φ (a q) (a' q)) (hψ : ∀ q, MapsSublevel v' v ψ (a' q) (a q))
    (h : Homotopy (φ ≫ ψ) (𝟙 _)) (s : ℤ)
    (hh : ∀ q, HomotopyMapsSublevel v v h (a q) (a (q + s))) (r : ℤ) (hr : 2 ≤ r)
    (hsr : s + 2 ≤ r) :
    (spectralSequenceMap hv hv' φ ha ha' hφ).hom r hr ≫
        (spectralSequenceMap hv' hv ψ ha' ha hψ).hom r hr = 𝟙 _ := by
  rw [← SpectralSequence.comp_hom _ _ r hr,
    ← spectralSequenceMap_comp hv hv' φ ha ha' hv ha ψ hφ hψ fun q ↦ (hφ q).comp (hψ q),
    spectralSequenceMap_hom_eq_of_homotopy hv hv ha ha h _ (fun q ↦ mapsSublevel_id v (a q)) s hh
      r hr hsr, spectralSequenceMap_id, SpectralSequence.id_hom _ r hr]

/-- **A composite homotopic to the identity through a filtered homotopy induces the identity.**
If `φ` carries each sublevel `a q` into the sublevel `a' q`, `ψ` carries each `a' q` into `a q`,
and a homotopy from `φ ≫ ψ` to the identity carries each sublevel `a q` into itself, then the
morphisms of critical-value spectral sequences induced by `φ` and `ψ` compose to the identity. -/
theorem spectralSequenceMap_comp_eq_id_of_homotopy
    {ψ : B'.chainComplex hboundary' hpushforward' ⟶ B.chainComplex hboundary hpushforward}
    (hφ : ∀ q, MapsSublevel v v' φ (a q) (a' q)) (hψ : ∀ q, MapsSublevel v' v ψ (a' q) (a q))
    (h : Homotopy (φ ≫ ψ) (𝟙 _)) (hh : ∀ q, HomotopyMapsSublevel v v h (a q) (a q)) :
    spectralSequenceMap hv hv' φ ha ha' hφ ≫ spectralSequenceMap hv' hv ψ ha' ha hψ = 𝟙 _ :=
  SpectralSequence.hom_ext fun r hr ↦ by
    rw [SpectralSequence.comp_hom, SpectralSequence.id_hom]
    exact spectralSequenceMap_comp_hom_eq_id_of_homotopy hv hv' ha ha' hφ hψ h 0
      (by simpa using hh) r hr (by lia)

/-- **A filtered homotopy equivalence of Bott complexes induces an isomorphism of critical-value
spectral sequences.** If a homotopy equivalence `e` of Bott complexes and its inverse carry each
sublevel `a q` into the sublevel `a' q`, respectively `a' q` into `a q`, and so do its two
homotopies `e.inv ∘ e.hom ≃ id` and `e.hom ∘ e.inv ≃ id`, the morphisms of spectral sequences
induced by `e.hom` and `e.inv` are inverse to each other. -/
noncomputable def spectralSequenceIsoOfHomotopyEquiv
    (e : HomotopyEquiv (B.chainComplex hboundary hpushforward)
      (B'.chainComplex hboundary' hpushforward'))
    (he : ∀ q, MapsSublevel v v' e.hom (a q) (a' q))
    (he' : ∀ q, MapsSublevel v' v e.inv (a' q) (a q))
    (h₁ : ∀ q, HomotopyMapsSublevel v v e.homotopyHomInvId (a q) (a q))
    (h₂ : ∀ q, HomotopyMapsSublevel v' v' e.homotopyInvHomId (a' q) (a' q)) :
    B.spectralSequence v hv hboundary hpushforward ha ≅
      B'.spectralSequence v' hv' hboundary' hpushforward' ha' where
  hom := spectralSequenceMap hv hv' e.hom ha ha' he
  inv := spectralSequenceMap hv' hv e.inv ha' ha he'
  hom_inv_id :=
    spectralSequenceMap_comp_eq_id_of_homotopy hv hv' ha ha' he he' e.homotopyHomInvId h₁
  inv_hom_id :=
    spectralSequenceMap_comp_eq_id_of_homotopy hv' hv ha' ha he' he e.homotopyInvHomId h₂

/-- The isomorphism of spectral sequences induced by a filtered homotopy equivalence `e` is the
morphism induced by `e.hom`. -/
@[simp]
theorem spectralSequenceIsoOfHomotopyEquiv_hom
    (e : HomotopyEquiv (B.chainComplex hboundary hpushforward)
      (B'.chainComplex hboundary' hpushforward'))
    (he : ∀ q, MapsSublevel v v' e.hom (a q) (a' q))
    (he' : ∀ q, MapsSublevel v' v e.inv (a' q) (a q))
    (h₁ : ∀ q, HomotopyMapsSublevel v v e.homotopyHomInvId (a q) (a q))
    (h₂ : ∀ q, HomotopyMapsSublevel v' v' e.homotopyInvHomId (a' q) (a' q)) :
    (spectralSequenceIsoOfHomotopyEquiv hv hv' ha ha' e he he' h₁ h₂).hom =
      spectralSequenceMap hv hv' e.hom ha ha' he :=
  (rfl)

/-- The inverse of the isomorphism of spectral sequences induced by a filtered homotopy equivalence
`e` is the morphism induced by `e.inv`. -/
@[simp]
theorem spectralSequenceIsoOfHomotopyEquiv_inv
    (e : HomotopyEquiv (B.chainComplex hboundary hpushforward)
      (B'.chainComplex hboundary' hpushforward'))
    (he : ∀ q, MapsSublevel v v' e.hom (a q) (a' q))
    (he' : ∀ q, MapsSublevel v' v e.inv (a' q) (a q))
    (h₁ : ∀ q, HomotopyMapsSublevel v v e.homotopyHomInvId (a q) (a q))
    (h₂ : ∀ q, HomotopyMapsSublevel v' v' e.homotopyInvHomId (a' q) (a' q)) :
    (spectralSequenceIsoOfHomotopyEquiv hv hv' ha ha' e he he' h₁ h₂).inv =
      spectralSequenceMap hv' hv e.inv ha' ha he' :=
  (rfl)

/-- **A homotopy equivalence raising the sublevels by `s` induces isomorphisms from page `s + 2`
on.** If a homotopy equivalence `e` of Bott complexes and its inverse carry each sublevel `a q`
into the sublevel `a' q`, respectively `a' q` into `a q`, and its two homotopies carry each
sublevel `a q` into `a (q + s)`, respectively `a' q` into `a' (q + s)`, then the morphism of
critical-value spectral sequences induced by `e.hom` is an isomorphism on every page `r ≥ s + 2`. -/
theorem isIso_spectralSequenceMap_hom_of_homotopyEquiv
    (e : HomotopyEquiv (B.chainComplex hboundary hpushforward)
      (B'.chainComplex hboundary' hpushforward'))
    (he : ∀ q, MapsSublevel v v' e.hom (a q) (a' q))
    (he' : ∀ q, MapsSublevel v' v e.inv (a' q) (a q)) (s : ℤ)
    (h₁ : ∀ q, HomotopyMapsSublevel v v e.homotopyHomInvId (a q) (a (q + s)))
    (h₂ : ∀ q, HomotopyMapsSublevel v' v' e.homotopyInvHomId (a' q) (a' (q + s))) (r : ℤ)
    (hr : 2 ≤ r) (hsr : s + 2 ≤ r) :
    IsIso ((spectralSequenceMap hv hv' e.hom ha ha' he).hom r hr) :=
  ⟨(spectralSequenceMap hv' hv e.inv ha' ha he').hom r hr,
    spectralSequenceMap_comp_hom_eq_id_of_homotopy hv hv' ha ha' he he' e.homotopyHomInvId s h₁
      r hr hsr,
    spectralSequenceMap_comp_hom_eq_id_of_homotopy hv' hv ha' ha he' he e.homotopyInvHomId s h₂
      r hr hsr⟩

end Homotopy

end BottChainData

end TauCeti
