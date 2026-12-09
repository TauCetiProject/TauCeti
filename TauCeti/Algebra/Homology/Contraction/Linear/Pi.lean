/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Contraction.Linear.Basic
public import TauCeti.LinearAlgebra.Pi.Map

/-!
# Products of special contractions

A family of special contractions `c i` of `(M i, dM i)` onto `(N i, dN i)` gives a special
contraction of the product `(∀ i, M i)`, with the coordinatewise differential
`LinearMap.piMap dM`, onto `(∀ i, N i)` with `LinearMap.piMap dN`: its inclusion, projection and
homotopy act coordinatewise (`TauCeti.LinearSpecialContraction.pi`).

Over a finite index set this is the *diagonal* contraction of a direct sum of complexes: its
inclusion and projection intertwine the coordinate idempotents `single i ∘ proj i` of the two
products, and its homotopy commutes with them
(`TauCeti.LinearSpecialContraction.pi_incl_comp_single_comp_proj`,
`TauCeti.LinearSpecialContraction.single_comp_proj_comp_pi_proj`,
`TauCeti.LinearSpecialContraction.commute_single_comp_proj_pi_homotopy`). These are the hypotheses
under which the perturbation lemma for strictly triangular perturbations
(`TauCeti.Algebra.Homology.Contraction.Perturbation.Triangular`) transfers the arrows between the
summands of a direct sum of complexes to the contracted summands.

## Main definitions

* `TauCeti.LinearSpecialContraction.pi`: the product of a family of special contractions.

## Main results

* `TauCeti.LinearSpecialContraction.pi_incl_comp_single_comp_proj`,
  `TauCeti.LinearSpecialContraction.single_comp_proj_comp_pi_proj`,
  `TauCeti.LinearSpecialContraction.commute_single_comp_proj_pi_homotopy`: the product contraction
  is diagonal with respect to the coordinate idempotents.
-/

public section

namespace TauCeti.LinearSpecialContraction

open LinearMap

variable {R : Type*} [Semiring R] {ι : Type*} {M N : ι → Type*} [∀ i, AddCommGroup (M i)]
  [∀ i, Module R (M i)] [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
  {dM : ∀ i, Module.End R (M i)} {dN : ∀ i, Module.End R (N i)}
  (c : ∀ i, LinearSpecialContraction (dM i) (dN i))

/-- **The product of special contractions.** Special contractions `c i` of `(M i, dM i)` onto
`(N i, dN i)` give a special contraction of `(∀ i, M i)`, with the coordinatewise differential,
onto `(∀ i, N i)`, whose inclusion, projection and homotopy act coordinatewise. -/
def pi : LinearSpecialContraction (piMap dM) (piMap dN) where
  incl := piMap fun i ↦ (c i).incl
  proj := piMap fun i ↦ (c i).proj
  homotopy := piMap fun i ↦ (c i).homotopy
  dM_comp_incl := LinearMap.ext fun x ↦ funext fun i ↦ (c i).dM_incl_apply (x i)
  proj_comp_dM := LinearMap.ext fun x ↦ funext fun i ↦ (c i).proj_dM_apply (x i)
  proj_comp_incl := LinearMap.ext fun x ↦ funext fun i ↦ (c i).proj_incl_apply (x i)
  dM_comp_homotopy_add_homotopy_comp_dM := LinearMap.ext fun x ↦ funext fun i ↦
    LinearMap.congr_fun (c i).dM_comp_homotopy_add_homotopy_comp_dM (x i)
  homotopy_comp_incl := LinearMap.ext fun x ↦ funext fun i ↦
    LinearMap.congr_fun (c i).homotopy_comp_incl (x i)
  proj_comp_homotopy := LinearMap.ext fun x ↦ funext fun i ↦
    LinearMap.congr_fun (c i).proj_comp_homotopy (x i)
  homotopy_comp_homotopy := LinearMap.ext fun x ↦ funext fun i ↦
    LinearMap.congr_fun (c i).homotopy_comp_homotopy (x i)

/-- The inclusion of the product contraction acts coordinatewise. -/
@[simp]
theorem pi_incl : (pi c).incl = piMap fun i ↦ (c i).incl :=
  (rfl)

/-- The projection of the product contraction acts coordinatewise. -/
@[simp]
theorem pi_proj : (pi c).proj = piMap fun i ↦ (c i).proj :=
  (rfl)

/-- The homotopy of the product contraction acts coordinatewise. -/
@[simp]
theorem pi_homotopy : (pi c).homotopy = piMap fun i ↦ (c i).homotopy :=
  (rfl)

variable [DecidableEq ι]

/-- The inclusion of the product contraction intertwines the coordinate idempotents. -/
theorem pi_incl_comp_single_comp_proj (i : ι) :
    (pi c).incl ∘ₗ single R N i ∘ₗ proj i = single R M i ∘ₗ proj i ∘ₗ (pi c).incl :=
  piMap_comp_single_comp_proj _ i

/-- The projection of the product contraction intertwines the coordinate idempotents. -/
theorem single_comp_proj_comp_pi_proj (i : ι) :
    single R N i ∘ₗ proj i ∘ₗ (pi c).proj = (pi c).proj ∘ₗ single R M i ∘ₗ proj i :=
  (piMap_comp_single_comp_proj _ i).symm

/-- The homotopy of the product contraction commutes with the coordinate idempotents. -/
theorem commute_single_comp_proj_pi_homotopy (i : ι) :
    Commute (single R M i ∘ₗ proj i : Module.End R (∀ i, M i)) (pi c).homotopy :=
  commute_single_comp_proj_piMap _ i

end TauCeti.LinearSpecialContraction
