/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Contraction.Linear.Homology.Equiv
public import TauCeti.Algebra.Homology.Contraction.Linear.Normalization
public import TauCeti.Algebra.Homology.SquareZero.Cone
public import TauCeti.Algebra.Homology.SquareZero.HomotopyEquiv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Contractions as homotopy equivalences, and the mapping cone of a homotopy equivalence

A chain homotopy equivalence between a module `M` with an endomorphism `dM` and a module `N` with
an endomorphism `dN` (`TauCeti.LinearHomotopyEquiv dM dN`) consists of linear maps `f : M → N` and
`g : N → M` commuting with the endomorphisms and homotopies `h` on `M` and `k` on `N` with

`g f - 1 = dM h + h dM`,   `f g - 1 = dN k + k dN`.

A contraction is a homotopy equivalence between the retract and the module it retracts
(`TauCeti.LinearContraction.toLinearHomotopyEquiv`), and the isomorphism of homologies this
homotopy equivalence induces is the one induced by the inclusion of the contraction
(`TauCeti.LinearContraction.toLinearHomotopyEquiv_homologyEquiv`).

The mapping cone of a map `f : M → N` commuting with the endomorphisms is `M × N` with the
endomorphism `(x, y) ↦ (-dM x, f x + dN y)` (`LinearMap.mappingCone`), which squares to zero
when `dM` and `dN` do (`LinearMap.mappingCone_comp_self`). The mapping cone of a homotopy
equivalence is contractible: it is a special contraction onto the zero module
(`TauCeti.LinearHomotopyEquiv.coneContraction`). The contracting homotopy is the normalization
`K D K` (`TauCeti.LinearHomotopyEquiv.coneContraction_homotopy`), with `D` the cone endomorphism, of
the homotopy `K` given by

`(x, y) ↦ (g y + h x, -k y + φ (g y) + φ (h x))`,   `φ = k f - f h`,

where the correction `φ g` and `φ h` to the naive block homotopy `(g y + h x, -k y)` accounts for
the homotopies `h` and `k` not being compatible with each other. An analogous correction appears
for curved differential graded right modules, in
`TauCeti.CurvedDGRightModuleCat.coneHomotopyContraction`, with a different formula: there the
correction `t = f α - β f` is applied to the first coordinate only and enters both components, as
`-g t` and `β t`, whereas here `φ` enters the second component only, through `φ g` and `φ h`. This
is the vertexwise input to the comparison of hypercubes of chain complexes whose vertex maps are
homotopy equivalences (`TauCeti.Algebra.Homology.Hypercube.HomotopyEquiv`).

The construction respects gradings. If `dM` and `dN` have degree `-c` and the homotopy equivalence
is graded with homotopies of degree `c` (`TauCeti.LinearHomotopyEquiv.IsGraded`), then the
contracting homotopy of the cone has degree `c` for the grading of the cone by the product of the
shift of the grading of `M` by `-c` and the grading of `N`
(`TauCeti.LinearHomotopyEquiv.IsGraded.isHomogeneous_coneContraction_homotopy`).

## Main definitions

* `TauCeti.LinearContraction.toLinearHomotopyEquiv`: the homotopy equivalence underlying a
  contraction.
* `TauCeti.LinearHomotopyEquiv.coneContraction`: the contraction of the mapping cone of a homotopy
  equivalence onto zero.

## Main results

* `TauCeti.LinearContraction.toLinearHomotopyEquiv_homologyEquiv`: the homotopy equivalence of a
  contraction induces the isomorphism of homologies `TauCeti.LinearContraction.homologyEquiv`.
* `TauCeti.LinearHomotopyEquiv.coneContraction_homotopy`: the explicit homotopy of the cone
  contraction.
* `TauCeti.LinearHomotopyEquiv.IsGraded.isHomogeneous_coneContraction_homotopy`: the cone
  contraction of a graded homotopy equivalence is graded.

## References

* C. A. Weibel, *An introduction to homological algebra*, Cambridge Studies in Advanced
  Mathematics 38, 1994, §1.5 (mapping cones).
-/

public section

namespace TauCeti

variable {R M N : Type*} [AddCommGroup M] [AddCommGroup N]

section Semiring

variable [Semiring R] [Module R M] [Module R N]

/-- **A contraction is a homotopy equivalence**: a contraction of `(M, dM)` onto `(N, dN)` gives
the homotopy equivalence from `(N, dN)` to `(M, dM)` whose forward map is the inclusion and whose
inverse is the projection, with the zero homotopy on `N` and the negative of the contracting
homotopy on `M`. -/
def LinearContraction.toLinearHomotopyEquiv {dM : Module.End R M} {dN : Module.End R N}
    (c : LinearContraction dM dN) : LinearHomotopyEquiv dN dM where
  hom := c.incl
  inv := c.proj
  homotopyHomInvId := 0
  homotopyInvHomId := -c.homotopy
  hom_comm := c.dM_comp_incl.symm
  inv_comm := c.proj_comp_dM
  homotopyHomInvId_comm := by simp
  homotopyInvHomId_comm := by
    simp only [c.incl_comp_proj, sub_sub_cancel_left, LinearMap.comp_neg, LinearMap.neg_comp]
    abel

@[simp]
theorem LinearContraction.toLinearHomotopyEquiv_hom {dM : Module.End R M} {dN : Module.End R N}
    (c : LinearContraction dM dN) : c.toLinearHomotopyEquiv.hom = c.incl :=
  (rfl)

@[simp]
theorem LinearContraction.toLinearHomotopyEquiv_inv {dM : Module.End R M} {dN : Module.End R N}
    (c : LinearContraction dM dN) : c.toLinearHomotopyEquiv.inv = c.proj :=
  (rfl)

/-- The homotopy on the retract of the homotopy equivalence of a contraction vanishes. -/
@[simp]
theorem LinearContraction.toLinearHomotopyEquiv_homotopyHomInvId {dM : Module.End R M}
    {dN : Module.End R N} (c : LinearContraction dM dN) :
    c.toLinearHomotopyEquiv.homotopyHomInvId = 0 :=
  (rfl)

/-- The homotopy on the retracted module of the homotopy equivalence of a contraction is the
negative of the contracting homotopy. -/
@[simp]
theorem LinearContraction.toLinearHomotopyEquiv_homotopyInvHomId {dM : Module.End R M}
    {dN : Module.End R N} (c : LinearContraction dM dN) :
    c.toLinearHomotopyEquiv.homotopyInvHomId = -c.homotopy :=
  (rfl)

/-! ### The mapping cone of a homotopy equivalence -/

namespace LinearHomotopyEquiv

variable {dM : Module.End R M} {dN : Module.End R N} (e : LinearHomotopyEquiv dM dN)

/-- The correction term `φ = k f - f h` of the cone homotopy. It anticommutes with the
endomorphisms (`LinearHomotopyEquiv.dN_conePhi_apply`). -/
private def conePhi : M →ₗ[R] N :=
  e.homotopyInvHomId ∘ₗ e.hom - e.hom ∘ₗ e.homotopyHomInvId

private theorem conePhi_apply (x : M) :
    e.conePhi x = e.homotopyInvHomId (e.hom x) - e.hom (e.homotopyHomInvId x) :=
  (rfl)

/-- `dN φ + φ dM = 0`. -/
private theorem dN_conePhi_apply (x : M) : dN (e.conePhi x) = -e.conePhi (dM x) := by
  have h₁ := e.hom_inv_apply (e.hom x)
  have h₂ := congrArg e.hom (e.inv_hom_apply x)
  rw [← e.hom_comm_apply] at h₁
  rw [map_add, map_add, e.hom_comm_apply] at h₂
  rw [conePhi_apply, conePhi_apply, map_sub]
  linear_combination (norm := abel) h₂ - h₁

/-- The contracting homotopy of the mapping cone before normalization,
`(x, y) ↦ (g y + h x, -k y + φ (g y) + φ (h x))`. -/
private def coneHomotopy : Module.End R (M × N) :=
  (e.inv ∘ₗ LinearMap.snd R M N + e.homotopyHomInvId ∘ₗ LinearMap.fst R M N).prod
    (-(e.homotopyInvHomId ∘ₗ LinearMap.snd R M N) + e.conePhi ∘ₗ e.inv ∘ₗ LinearMap.snd R M N +
      e.conePhi ∘ₗ e.homotopyHomInvId ∘ₗ LinearMap.fst R M N)

private theorem coneHomotopy_apply (x : M × N) :
    e.coneHomotopy x = (e.inv x.2 + e.homotopyHomInvId x.1, -e.homotopyInvHomId x.2 +
      e.conePhi (e.inv x.2) + e.conePhi (e.homotopyHomInvId x.1)) :=
  (rfl)

private theorem mappingCone_comp_coneHomotopy_add :
    LinearMap.mappingCone dM dN e.hom ∘ₗ e.coneHomotopy +
      e.coneHomotopy ∘ₗ LinearMap.mappingCone dM dN e.hom = LinearMap.id := by
  refine LinearMap.ext fun ⟨x, y⟩ ↦ ?_
  have hy := e.hom_inv_apply y
  have hx := e.inv_hom_apply x
  have hφy := e.dN_conePhi_apply (e.inv y)
  rw [← e.inv_comm_apply] at hφy
  have hφx := e.dN_conePhi_apply (e.homotopyHomInvId x)
  have hφ := congrArg e.conePhi hx
  rw [map_add, map_add] at hφ
  refine Prod.ext ?_ ?_
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, coneHomotopy_apply,
      LinearMap.mappingCone_apply, LinearMap.id_apply, map_add, map_neg, ← e.inv_comm_apply,
      Prod.fst_add]
    linear_combination (norm := abel) hx
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, coneHomotopy_apply,
      LinearMap.mappingCone_apply, LinearMap.id_apply, map_add, map_neg, ← e.inv_comm_apply,
      Prod.snd_add]
    rw [conePhi_apply e x] at hφ
    linear_combination (norm := abel) hy + hφy + hφx + hφ

/-- **The mapping cone of a homotopy equivalence is contractible**: a homotopy equivalence between
modules with square-zero endomorphisms gives a special contraction of its mapping cone
`(M × N, LinearMap.mappingCone dM dN hom)` onto the zero module. Its homotopy is the normalization
(`TauCeti.LinearContraction.normalize`) of `(x, y) ↦ (g y + h x, -k y + φ (g y) + φ (h x))`, where
`g` is the homotopy inverse, `h` and `k` are the homotopies and `φ = k ∘ hom - hom ∘ h`. -/
noncomputable def coneContraction (hM : dM ∘ₗ dM = 0) (hN : dN ∘ₗ dN = 0) :
    LinearSpecialContraction (LinearMap.mappingCone dM dN e.hom) (0 : Module.End R PUnit) :=
  LinearContraction.normalize
    { incl := 0
      proj := 0
      homotopy := e.coneHomotopy
      dM_comp_incl := by simp
      proj_comp_dM := by simp
      proj_comp_incl := Subsingleton.elim _ _
      dM_comp_homotopy_add_homotopy_comp_dM := by
        rw [e.mappingCone_comp_coneHomotopy_add, LinearMap.zero_comp, sub_zero] }
    (LinearMap.mappingCone_comp_self e.hom hM hN e.hom_comm)

/-- The homotopy of the cone contraction `TauCeti.LinearHomotopyEquiv.coneContraction` is
`K ∘ D ∘ K`, where `D` is the mapping cone endomorphism and
`K (x, y) = (g y + h x, -k y + φ (g y) + φ (h x))` with `φ = k ∘ hom - hom ∘ h`. -/
theorem coneContraction_homotopy (hM : dM ∘ₗ dM = 0) (hN : dN ∘ₗ dN = 0) :
    (e.coneContraction hM hN).homotopy =
      ((e.inv ∘ₗ LinearMap.snd R M N + e.homotopyHomInvId ∘ₗ LinearMap.fst R M N).prod
          ((e.homotopyInvHomId ∘ₗ e.hom - e.hom ∘ₗ e.homotopyHomInvId) ∘ₗ
              (e.inv ∘ₗ LinearMap.snd R M N + e.homotopyHomInvId ∘ₗ LinearMap.fst R M N) -
            e.homotopyInvHomId ∘ₗ LinearMap.snd R M N)) ∘ₗ
        LinearMap.mappingCone dM dN e.hom ∘ₗ
        ((e.inv ∘ₗ LinearMap.snd R M N + e.homotopyHomInvId ∘ₗ LinearMap.fst R M N).prod
          ((e.homotopyInvHomId ∘ₗ e.hom - e.hom ∘ₗ e.homotopyHomInvId) ∘ₗ
              (e.inv ∘ₗ LinearMap.snd R M N + e.homotopyHomInvId ∘ₗ LinearMap.fst R M N) -
            e.homotopyInvHomId ∘ₗ LinearMap.snd R M N)) := by
  have hK : e.coneHomotopy =
      (e.inv ∘ₗ LinearMap.snd R M N + e.homotopyHomInvId ∘ₗ LinearMap.fst R M N).prod
        ((e.homotopyInvHomId ∘ₗ e.hom - e.hom ∘ₗ e.homotopyHomInvId) ∘ₗ
            (e.inv ∘ₗ LinearMap.snd R M N + e.homotopyHomInvId ∘ₗ LinearMap.fst R M N) -
          e.homotopyInvHomId ∘ₗ LinearMap.snd R M N) := by
    refine LinearMap.ext fun x ↦ Prod.ext (by simp [coneHomotopy_apply]) ?_
    simp [coneHomotopy_apply, conePhi_apply]
    abel
  rw [coneContraction, LinearContraction.normalize_homotopy, ← hK]
  simp

end LinearHomotopyEquiv

end Semiring

section Ring

variable [Ring R] [Module R M] [Module R N]

/-- The isomorphism of homologies induced by the homotopy equivalence of a contraction is the
isomorphism `TauCeti.LinearContraction.homologyEquiv` induced by the inclusion of the
contraction. -/
@[simp]
theorem LinearContraction.toLinearHomotopyEquiv_homologyEquiv {dM : Module.End R M}
    {dN : Module.End R N} (c : LinearContraction dM dN) (hdM : dM ∘ₗ dM = 0) :
    c.toLinearHomotopyEquiv.homologyEquiv (c.dN_comp_dN_eq_zero hdM) hdM = c.homologyEquiv hdM := by
  ext x
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp

/-! ### Gradings -/

namespace LinearHomotopyEquiv

variable {dM : Module.End R M} {dN : Module.End R N} {e : LinearHomotopyEquiv dM dN}
  {ι : Type*} [AddCommGroup ι] {𝒜 : ι → Submodule R M} {ℬ : ι → Submodule R N} {c : ι}

/-- The correction term `φ = k f - f h` of a graded homotopy equivalence has the degree `c` of its
homotopies. -/
private theorem IsGraded.isHomogeneous_conePhi (he : e.IsGraded 𝒜 ℬ c) :
    LinearMap.IsHomogeneous e.conePhi 𝒜 ℬ c := by
  have h₁ := he.homotopyInvHomId.comp he.hom
  have h₂ := he.hom.comp he.homotopyHomInvId
  rw [zero_add] at h₁
  rw [add_zero] at h₂
  exact h₁.sub h₂

/-- The cone homotopy `(x, y) ↦ (g y + h x, -k y + φ (g y) + φ (h x))` of a graded homotopy
equivalence with homotopies of degree `c` has degree `c` for the grading of the mapping cone. -/
private theorem IsGraded.isHomogeneous_coneHomotopy (he : e.IsGraded 𝒜 ℬ c) :
    LinearMap.IsHomogeneous e.coneHomotopy (Graded.prod (Graded.shift 𝒜 (-c)) ℬ)
      (Graded.prod (Graded.shift 𝒜 (-c)) ℬ) c := by
  rw [LinearMap.isHomogeneous_def]
  intro p x hx
  rw [Graded.mem_prod, Graded.shift_apply] at hx
  rw [coneHomotopy_apply, Graded.mem_prod, Graded.shift_apply, add_neg_cancel_right]
  have hg := he.inv.map_mem hx.2
  have hh := he.homotopyHomInvId.map_mem hx.1
  rw [add_zero] at hg
  rw [neg_add_cancel_right] at hh
  have hφ := he.isHomogeneous_conePhi
  exact ⟨add_mem hg hh, add_mem (add_mem (neg_mem (he.homotopyInvHomId.map_mem hx.2))
    (hφ.map_mem hg)) (hφ.map_mem hh)⟩

/-- **The contraction of the mapping cone of a graded homotopy equivalence is graded.** Let the
endomorphisms `dM` and `dN` have degree `-c`, and let the homotopy equivalence `e` be graded with
homotopies of degree `c`. Then the contracting homotopy of its mapping cone
(`TauCeti.LinearHomotopyEquiv.coneContraction`) has degree `c` for the grading of the cone by the
product of the shift of `𝒜` by `-c` and `ℬ` (`LinearMap.IsHomogeneous.mappingCone`), in which an
element of degree `p` of `M` has degree `p + c`. -/
theorem IsGraded.isHomogeneous_coneContraction_homotopy (he : e.IsGraded 𝒜 ℬ c)
    (hdM : LinearMap.IsHomogeneous dM 𝒜 𝒜 (-c)) (hdN : LinearMap.IsHomogeneous dN ℬ ℬ (-c))
    (hM : dM ∘ₗ dM = 0) (hN : dN ∘ₗ dN = 0) :
    LinearMap.IsHomogeneous (e.coneContraction hM hN).homotopy
      (Graded.prod (Graded.shift 𝒜 (-c)) ℬ) (Graded.prod (Graded.shift 𝒜 (-c)) ℬ) c := by
  rw [coneContraction]
  -- The normalization lemma is stated for endomorphisms of degree `q` and homotopies of degree
  -- `-q`; here `q = -c`.
  convert LinearContraction.isHomogeneous_normalize_homotopy _ _
    (ℬ := fun _ ↦ (⊤ : Submodule R PUnit)) (hdM.mappingCone hdN he.hom) ?hi ?hp ?hh using 1
  · rw [neg_neg]
  case hi | hp => exact LinearMap.isHomogeneous_zero _ _ _
  case hh =>
    rw [neg_neg]
    exact he.isHomogeneous_coneHomotopy

end LinearHomotopyEquiv

end Ring

end TauCeti
