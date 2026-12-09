/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import TauCeti.Algebra.Homology.Contraction.Linear.BaseChange
public import TauCeti.Algebra.Homology.Hypercube.Transfer
public import TauCeti.Algebra.Homology.SquareZero.Bockstein
public import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.LinearAlgebra.TensorProduct.BaseChange

/-!
# Change of coefficients for hypercubes of chain complexes

Let `A` be an algebra over a commutative ring `R`, such as `R ⧸ (r)` or a field of fractions. The
surgery hypercubes of Heegaard Floer theory are built with integral coefficients and signs, while
many of their comparisons are proved modulo two. This file passes hypercubes, their maps and their
homotopies to coefficients in `A` by extension of scalars, shows that this commutes with the
homological perturbation transfer of `TauCeti.Algebra.Homology.Hypercube.Transfer`, and compares
the homology of a hypercube with that of its reduction modulo a regular element.

**Base change.** The base change `H.baseChange A` of a hypercube `H` with modules `C S` at the
vertices and arrows `D_{S,T}` is the hypercube over `A` with the modules `A ⊗[R] C S` and the
arrows `D_{S,T}.baseChange A` (`TauCeti.ChainHypercube.baseChange`). Base change is additive and
compatible with composition, so the hypercube relation passes to the base change; in the same way
maps and homotopies of hypercubes base change (`TauCeti.ChainHypercube.Hom.baseChange`,
`TauCeti.ChainHypercube.Hom.Homotopy.baseChange`), compatibly with identities and composition. For
commutative `A`, Mathlib's isomorphism `TensorProduct.piRight` of `A ⊗[R] Π S, C S` with
`Π S, A ⊗[R] C S` carries the base change of the total differential of `H` to the total
differential of `H.baseChange A` (`TauCeti.ChainHypercube.piRight_comp_baseChange_total`), and
likewise for total maps and homotopies. So the total complex of the base change is the base
change of the total complex.

**Base change commutes with the transfer.** The components `X_{S,T}` of the perturbation operator
are determined by the recursion `X_{S,T} = D_{S,T} - ∑_{S ⊂ U ⊂ T} D_{U,T} h_U X_{S,U}` along
strictly increasing paths of the cube, a finite expression in the arrows and the homotopies of the
vertex contractions. So the components for the base-changed data are the base changes of the
`X_{S,T}` (`TauCeti.ChainHypercube.transferSeries_baseChange`): transferring the base change of
`H` along the base changes of the vertex contractions
(`TauCeti.LinearSpecialContraction.baseChange`) gives the base change of the transferred
hypercube (`TauCeti.ChainHypercube.transfer_baseChange`), and the same holds for the inclusion,
the projection and the homotopy relating a hypercube to its transfer. For instance a hypercube
reduced over `ℤ` by Gaussian elimination at the vertices reduces modulo two to the hypercube
obtained by reducing modulo two first.

**Reduction modulo a regular element.** Reducing the coefficients does not commute with homology.
Let `r : R` act injectively on every vertex module, and write `R ⧸ (r)` for
`R ⧸ Ideal.span {r}`. The coefficient map `x ↦ (1 ⊗ x_S)_S`
from the total complex of `H` to the total complex of `H.baseChange (R ⧸ (r))` is a chain map
(`TauCeti.ChainHypercube.piRight_comp_mkSemilinear_comp_total`), onto and with kernel `r` times the
total complex, so the total complexes form a short exact sequence
`0 → Tot H --r--> Tot H → Tot (H.baseChange (R ⧸ (r))) → 0`. Its connecting map is the
**Bockstein map** `TauCeti.ChainHypercube.bockstein`, and the exact triangle

`H(Tot H) --r--> H(Tot H) --> H(Tot (H.baseChange (R ⧸ (r)))) --β--> H(Tot H) --r--> H(Tot H)`

(`TauCeti.ChainHypercube.exact_smul_homologyMap`,
`TauCeti.ChainHypercube.exact_homologyMap_bockstein`, `TauCeti.ChainHypercube.exact_bockstein_smul`)
is the universal coefficient sequence `0 → H ⧸ r H → H(reduced) → H[r] → 0`: the classes of the
reduced hypercube which are not reductions of integral classes are measured by the `r`-torsion of
the homology, which is `Tor₁(H, R ⧸ (r))` when `r` is moreover a nonzerodivisor of `R`. The
reduction of homology classes is onto exactly when the homology of the total complex of `H` has no
`r`-torsion (`TauCeti.ChainHypercube.homologyMap_surjective_iff_isSMulRegular`).

## Main definitions

* `TauCeti.ChainHypercube.baseChange`: the base change of a hypercube.
* `TauCeti.ChainHypercube.Hom.baseChange`: the base change of a map of hypercubes.
* `TauCeti.ChainHypercube.Hom.Homotopy.baseChange`: the base change of a homotopy.
* `TauCeti.ChainHypercube.bockstein`: the Bockstein map of the reduction of a hypercube modulo a
  regular element.

## Main results

* `TauCeti.ChainHypercube.piRight_comp_baseChange_total`,
  `TauCeti.ChainHypercube.Hom.piRight_comp_baseChange_total`,
  `TauCeti.ChainHypercube.Hom.Homotopy.piRight_comp_baseChange_total`: base change of the total
  differential, of total maps and of total homotopies.
* `TauCeti.ChainHypercube.Hom.baseChange_id`, `TauCeti.ChainHypercube.Hom.baseChange_comp`: base
  change preserves identities and composition of maps.
* `TauCeti.ChainHypercube.transferSeries_baseChange`, `TauCeti.ChainHypercube.transfer_baseChange`:
  base change commutes with the transfer.
* `TauCeti.ChainHypercube.piRight_comp_mkSemilinear_comp_total`,
  `TauCeti.ChainHypercube.Hom.piRight_comp_mkSemilinear_comp_total`: the coefficient map is a chain
  map, natural in maps of hypercubes.
* `TauCeti.ChainHypercube.bockstein_homologyπ`: the Bockstein map on classes.
* `TauCeti.ChainHypercube.exact_smul_homologyMap`,
  `TauCeti.ChainHypercube.exact_homologyMap_bockstein`,
  `TauCeti.ChainHypercube.exact_bockstein_smul`: the Bockstein triangle of the reduction modulo a
  regular element.
* `TauCeti.ChainHypercube.homologyMap_surjective_iff_isSMulRegular`: every class of the reduced
  hypercube is the reduction of a class of `H` exactly when the homology of `H` has no
  `r`-torsion.

## References

* C. Manolescu and P. Ozsváth, *Heegaard Floer homology and integer surgeries on links*,
  arXiv:1011.1317 (hypercubes of chain complexes and homological perturbation).
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  Theorem 3.6.2 (the universal coefficient theorem).
-/

public section

open Finset TensorProduct

namespace TauCeti.ChainHypercube

/-! ### Base-changed hypercubes and maps -/

section Semiring

variable {R ι : Type*} [CommSemiring R] (A : Type*) [Semiring A] [Algebra R A] [Fintype ι]
  {C C' C'' : Finset ι → Type*} [∀ S, AddCommMonoid (C S)] [∀ S, Module R (C S)]
  [∀ S, AddCommMonoid (C' S)] [∀ S, Module R (C' S)]
  [∀ S, AddCommMonoid (C'' S)] [∀ S, Module R (C'' S)]

/-- The **base change of a hypercube** of chain complexes along an `R`-algebra `A`: the hypercube
over `A` whose vertex modules are the base changes `A ⊗[R] C S` and whose arrows are the base
changes `D_{S,T}.baseChange A` of the arrows of `H`. -/
-- `@[expose]` is mandated by the module system: the exported transfer statements below take the
-- base-changed vertex contractions `(c S).baseChange A`, contractions of
-- `(H.arrow S S).baseChange A`, as contractions of the vertex differentials
-- `(H.baseChange A).arrow S S`, and an exported statement may unfold only exposed definitions.
@[expose]
noncomputable def baseChange (H : ChainHypercube R C) :
    ChainHypercube A (fun S ↦ A ⊗[R] C S) where
  arrow S T := (H.arrow S T).baseChange A
  arrow_eq_zero S T h := by rw [H.arrow_eq_zero h, LinearMap.baseChange_zero]
  sum_arrow_comp_arrow_of_subset S T _ := by
    simp only [← LinearMap.baseChange_comp, ← LinearMap.baseChange_sum, H.sum_arrow_comp_arrow,
      LinearMap.baseChange_zero]

/-- The arrows of the base-changed hypercube are the base changes of the arrows. -/
@[simp]
theorem arrow_baseChange (H : ChainHypercube R C) (S T : Finset ι) :
    (H.baseChange A).arrow S T = (H.arrow S T).baseChange A :=
  (rfl)

namespace Hom

variable {H : ChainHypercube R C} {H' : ChainHypercube R C'} {H'' : ChainHypercube R C''}

/-- The **base change of a map of hypercubes** `F` from `H` to `H'` along an `R`-algebra `A`: the
map from the base change of `H` to the base change of `H'` whose components are the base changes
`F_{S,T}.baseChange A` of the components of `F`. -/
noncomputable def baseChange (F : Hom H H') : Hom (H.baseChange A) (H'.baseChange A) where
  arrow S T := (F.arrow S T).baseChange A
  arrow_eq_zero S T h := by rw [F.arrow_eq_zero h, LinearMap.baseChange_zero]
  sum_comp_arrow_eq_sum_arrow_comp_of_subset S T _ := by
    simp only [arrow_baseChange, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_sum,
      F.sum_comp_arrow_eq_sum_arrow_comp]

/-- The components of the base-changed map are the base changes of the components. -/
@[simp]
theorem arrow_baseChange (F : Hom H H') (S T : Finset ι) :
    (F.baseChange A).arrow S T = (F.arrow S T).baseChange A :=
  (rfl)

variable [DecidableEq ι]

variable (H) in
/-- **Base change preserves identities**: the base change of the identity map of `H` is the
identity map of the base change of `H`. -/
@[simp]
theorem baseChange_id : (Hom.id H).baseChange A = Hom.id (H.baseChange A) := by
  ext1
  funext S T
  by_cases h : S = T
  · subst h
    simp
  · rw [arrow_baseChange, arrow_id_of_ne h, arrow_id_of_ne h, LinearMap.baseChange_zero]

/-- **Base change preserves composition**: the base change of a composite of maps of hypercubes is
the composite of their base changes. -/
@[simp]
theorem baseChange_comp (G : Hom H' H'') (F : Hom H H') :
    (G.comp F).baseChange A = (G.baseChange A).comp (F.baseChange A) := by
  ext1
  funext S T
  simp [LinearMap.baseChange_comp, LinearMap.baseChange_sum]

end Hom

end Semiring

/-! ### Base-changed homotopies -/

section Ring

variable {R ι : Type*} [CommRing R] (A : Type*) [Ring A] [Algebra R A] [Fintype ι]
  {C C' : Finset ι → Type*} [∀ S, AddCommGroup (C S)] [∀ S, Module R (C S)]
  [∀ S, AddCommGroup (C' S)] [∀ S, Module R (C' S)]

namespace Hom.Homotopy

variable {H : ChainHypercube R C} {H' : ChainHypercube R C'} {F G : Hom H H'}

/-- The **base change of a homotopy** `K` between maps `F` and `G` of hypercubes along an
`R`-algebra `A`: the homotopy between the base changes of `F` and `G` whose components are the
base changes `K_{S,T}.baseChange A` of the components of `K`. -/
noncomputable def baseChange (K : Homotopy F G) :
    Homotopy (F.baseChange A) (G.baseChange A) where
  arrow S T := (K.arrow S T).baseChange A
  arrow_eq_zero S T h := by rw [K.arrow_eq_zero h, LinearMap.baseChange_zero]
  arrow_sub_arrow_of_subset S T _ := by
    simp only [Hom.arrow_baseChange, ChainHypercube.arrow_baseChange,
      ← LinearMap.baseChange_comp, ← LinearMap.baseChange_sum, ← LinearMap.baseChange_add,
      ← LinearMap.baseChange_sub, K.arrow_sub_arrow]

/-- The components of the base-changed homotopy are the base changes of the components. -/
@[simp]
theorem arrow_baseChange (K : Homotopy F G) (S T : Finset ι) :
    (K.baseChange A).arrow S T = (K.arrow S T).baseChange A :=
  (rfl)

end Hom.Homotopy

/-! ### Base change commutes with the transfer -/

section Transfer

variable [DecidableEq ι] {N : Finset ι → Type*} [∀ S, AddCommGroup (N S)] [∀ S, Module R (N S)]
  (H : ChainHypercube R C) {dN : ∀ S, Module.End R (N S)}
  (c : ∀ S, LinearSpecialContraction (H.arrow S S) (dN S))

/-- **Base change commutes with the perturbation operator.** The components `X_{S,T}` of the
perturbation operator of the base-changed hypercube, for the base-changed vertex contractions, are
the base changes of the components of the perturbation operator of `H`. -/
@[simp]
theorem transferSeries_baseChange (S T : Finset ι) :
    (H.baseChange A).transferSeries (fun U ↦ (c U).baseChange A) S T =
      (H.transferSeries c S T).baseChange A := by
  induction T using Finset.strongInduction with
  | H T ih =>
    by_cases hST : S = T
    · subst hST
      simp [(H.baseChange A).transferSeries_self (fun U ↦ (c U).baseChange A)]
    · rw [(H.baseChange A).transferSeries_eq_sub_sum (fun U ↦ (c U).baseChange A) hST,
        transferSeries_eq_sub_sum _ _ hST, LinearMap.baseChange_sub, LinearMap.baseChange_sum]
      refine congrArg₂ (· - ·) rfl (sum_congr rfl fun U hU ↦ ?_)
      simp [ih U (mem_Ioo.1 hU).2, LinearMap.baseChange_comp]

/-- **Base change commutes with the transfer.** Transferring the base change of `H` along the base
changes of the vertex contractions gives the base change of the hypercube transferred along the
vertex contractions. -/
@[simp]
theorem transfer_baseChange :
    (H.baseChange A).transfer (fun S ↦ (c S).baseChange A) = (H.transfer c).baseChange A := by
  refine ChainHypercube.ext (funext₂ fun S T ↦ ?_)
  by_cases h : S = T
  · subst h
    simp [(H.baseChange A).arrow_transfer_self (fun U ↦ (c U).baseChange A)]
  · simp [arrow_transfer_of_ne _ _ h,
      (H.baseChange A).arrow_transfer_of_ne (fun U ↦ (c U).baseChange A) h,
      LinearMap.baseChange_comp]

/-- The components of the inclusion of the transfer of the base-changed hypercube are the base
changes of the components of the inclusion of the transfer of `H`. -/
@[simp]
theorem arrow_transferIncl_baseChange (S T : Finset ι) :
    ((H.baseChange A).transferIncl (fun U ↦ (c U).baseChange A)).arrow S T =
      ((H.transferIncl c).arrow S T).baseChange A := by
  by_cases h : S = T
  · subst h
    simp [(H.baseChange A).arrow_transferIncl_self (fun U ↦ (c U).baseChange A)]
  · simp [arrow_transferIncl_of_ne _ _ h,
      (H.baseChange A).arrow_transferIncl_of_ne (fun U ↦ (c U).baseChange A) h,
      LinearMap.baseChange_comp]

/-- The components of the projection onto the transfer of the base-changed hypercube are the base
changes of the components of the projection onto the transfer of `H`. -/
@[simp]
theorem arrow_transferProj_baseChange (S T : Finset ι) :
    ((H.baseChange A).transferProj (fun U ↦ (c U).baseChange A)).arrow S T =
      ((H.transferProj c).arrow S T).baseChange A := by
  by_cases h : S = T
  · subst h
    simp [(H.baseChange A).arrow_transferProj_self (fun U ↦ (c U).baseChange A)]
  · simp [arrow_transferProj_of_ne _ _ h,
      (H.baseChange A).arrow_transferProj_of_ne (fun U ↦ (c U).baseChange A) h,
      LinearMap.baseChange_comp]

/-- The components of the homotopy relating the base-changed hypercube to its transfer are the
base changes of the components of the homotopy relating `H` to its transfer. -/
@[simp]
theorem arrow_transferHomotopy_baseChange (S T : Finset ι) :
    ((H.baseChange A).transferHomotopy (fun U ↦ (c U).baseChange A)).arrow S T =
      ((H.transferHomotopy c).arrow S T).baseChange A := by
  by_cases h : S = T
  · subst h
    simp [(H.baseChange A).arrow_transferHomotopy_self (fun U ↦ (c U).baseChange A)]
  · simp [arrow_transferHomotopy_of_ne _ _ h,
      (H.baseChange A).arrow_transferHomotopy_of_ne (fun U ↦ (c U).baseChange A) h,
      LinearMap.baseChange_comp]

end Transfer

end Ring

/-! ### Total complexes of base-changed hypercubes -/

section Total

variable {R ι : Type*} [CommSemiring R] (A : Type*) [CommSemiring A] [Algebra R A] [Fintype ι]
  [DecidableEq ι] {C C' : Finset ι → Type*} [∀ S, AddCommMonoid (C S)] [∀ S, Module R (C S)]
  [∀ S, AddCommMonoid (C' S)] [∀ S, Module R (C' S)]

/-- The isomorphism `TensorProduct.piRight` of `A ⊗[R] Π S, C S` with `Π S, A ⊗[R] C S` carries the
base change of a linear map assembled from blocks `f S T` to the map assembled from the base
changes of the blocks. -/
private theorem piRight_comp_baseChange_ofBlocks (f : ∀ S T, C S →ₗ[R] C' T) :
    (piRight R A A C').toLinearMap ∘ₗ (LinearMap.ofBlocks f).baseChange A =
      LinearMap.ofBlocks (fun S T ↦ (f S T).baseChange A) ∘ₗ (piRight R A A C).toLinearMap := by
  ext a x T
  simp [LinearMap.ofBlocks_apply, tmul_sum]

/-- **The total complex of the base change is the base change of the total complex**: the
isomorphism `TensorProduct.piRight` of `A ⊗[R] Π S, C S` with `Π S, A ⊗[R] C S` carries the base
change of the total differential of `H` to the total differential of `H.baseChange A`. -/
theorem piRight_comp_baseChange_total (H : ChainHypercube R C) :
    (piRight R A A C).toLinearMap ∘ₗ H.total.baseChange A =
      (H.baseChange A).total ∘ₗ (piRight R A A C).toLinearMap := by
  rw [total_def, total_def]
  exact piRight_comp_baseChange_ofBlocks A H.arrow

/-- The **coefficient map** `x ↦ (1 ⊗ x_S)_S` from the total complex of `H` to the total complex of
its base change is a chain map. It is semilinear along `algebraMap R A`. -/
theorem piRight_comp_mkSemilinear_comp_total (H : ChainHypercube R C) :
    (piRight R A A C).toLinearMap ∘ₛₗ mkSemilinear R A ∘ₛₗ H.total =
      (H.baseChange A).total ∘ₛₗ (piRight R A A C).toLinearMap ∘ₛₗ mkSemilinear R A := by
  ext x T
  simp [tmul_sum]

namespace Hom

variable {H : ChainHypercube R C} {H' : ChainHypercube R C'}

/-- The isomorphisms `TensorProduct.piRight` carry the base change of the total map of `F` to the
total map of its base change. -/
theorem piRight_comp_baseChange_total (F : Hom H H') :
    (piRight R A A C').toLinearMap ∘ₗ F.total.baseChange A =
      (F.baseChange A).total ∘ₗ (piRight R A A C).toLinearMap := by
  rw [total_def, total_def]
  exact piRight_comp_baseChange_ofBlocks A F.arrow

/-- **The coefficient map is natural**: it carries the total map of `F` to the total map of the
base change of `F`. -/
theorem piRight_comp_mkSemilinear_comp_total (F : Hom H H') :
    (piRight R A A C').toLinearMap ∘ₛₗ mkSemilinear R A ∘ₛₗ F.total =
      (F.baseChange A).total ∘ₛₗ (piRight R A A C).toLinearMap ∘ₛₗ mkSemilinear R A := by
  ext x T
  simp [tmul_sum]

end Hom

end Total

namespace Hom.Homotopy

variable {R ι : Type*} [CommRing R] (A : Type*) [CommRing A] [Algebra R A] [Fintype ι]
  [DecidableEq ι] {C C' : Finset ι → Type*} [∀ S, AddCommGroup (C S)] [∀ S, Module R (C S)]
  [∀ S, AddCommGroup (C' S)] [∀ S, Module R (C' S)]
  {H : ChainHypercube R C} {H' : ChainHypercube R C'} {F G : Hom H H'}

/-- The isomorphisms `TensorProduct.piRight` carry the base change of the total homotopy of `K` to
the total homotopy of its base change. -/
theorem piRight_comp_baseChange_total (K : Homotopy F G) :
    (piRight R A A C').toLinearMap ∘ₗ K.total.baseChange A =
      (K.baseChange A).total ∘ₗ (piRight R A A C).toLinearMap := by
  rw [total_def, total_def]
  exact piRight_comp_baseChange_ofBlocks A K.arrow

end Hom.Homotopy

/-! ### Reduction modulo a regular element -/

section Reduction

open Function LinearMap

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] {C : Finset ι → Type*}
  [∀ S, AddCommGroup (C S)] [∀ S, Module R (C S)] (H : ChainHypercube R C) {r : R}
  (hr : ∀ S, IsSMulRegular (C S) r)

/-- The coefficient map to the reduction modulo `r` sends `x` to `(1 ⊗ x_S)_S`. -/
private theorem reduction_apply (x : (S : Finset ι) → C S) :
    ((piRight R (R ⧸ Ideal.span {r}) (R ⧸ Ideal.span {r}) C).toLinearMap ∘ₛₗ
      mkSemilinear R (R ⧸ Ideal.span {r})) x = fun S ↦ (1 : R ⧸ Ideal.span {r}) ⊗ₜ[R] x S := by
  rw [LinearMap.comp_apply, mkSemilinear_apply, LinearEquiv.coe_toLinearMap, piRight_apply,
    piRightHom_tmul]

/-- The coefficient map to the reduction modulo `r` is onto. -/
private theorem surjective_reduction :
    Surjective ((piRight R (R ⧸ Ideal.span {r}) (R ⧸ Ideal.span {r}) C).toLinearMap ∘ₛₗ
      mkSemilinear R (R ⧸ Ideal.span {r}) (T := (S : Finset ι) → C S)) := fun y ↦ by
  choose x hx using fun S ↦ exists_one_tmul_eq (Ideal.span {r}) (y S)
  exact ⟨x, by rw [reduction_apply]; exact funext hx⟩

/-- The kernel of the coefficient map to the reduction modulo `r` is `r` times the total
complex. -/
private theorem exact_smul_reduction :
    Exact (r • · : ((S : Finset ι) → C S) → (S : Finset ι) → C S)
      ((piRight R (R ⧸ Ideal.span {r}) (R ⧸ Ideal.span {r}) C).toLinearMap ∘ₛₗ
        mkSemilinear R (R ⧸ Ideal.span {r}) (T := (S : Finset ι) → C S)) := fun x ↦ by
  simp only [reduction_apply, funext_iff, Pi.zero_apply, one_tmul_eq_zero_iff_exists_smul_eq,
    Set.mem_range]
  refine ⟨fun h ↦ ?_, fun ⟨y, hy⟩ S ↦ ⟨y S, by rw [← hy]; rfl⟩⟩
  choose y hy using h
  exact ⟨y, hy⟩

/-- The **Bockstein map** of the reduction of a hypercube `H` modulo an element `r` regular on
every vertex module: the connecting map `LinearMap.bockstein` from the homology of the total
complex of `H.baseChange (R ⧸ (r))` to the homology of the total complex of `H`, of the short
exact sequence `0 → Tot H --r--> Tot H → Tot (H.baseChange (R ⧸ (r))) → 0`. It sends the class of
the reduction of a chain `b` with `D b = r a` to the class of `a`. -/
noncomputable def bockstein :
    (H.baseChange (R ⧸ Ideal.span {r})).total.homology
        (H.baseChange (R ⧸ Ideal.span {r})).total_comp_total →+
      H.total.homology H.total_comp_total :=
  LinearMap.bockstein H.total_comp_total (H.baseChange (R ⧸ Ideal.span {r})).total_comp_total
    (IsSMulRegular.pi hr) surjective_reduction exact_smul_reduction
    (H.piRight_comp_mkSemilinear_comp_total (R ⧸ Ideal.span {r}))

/-- **The Bockstein map on classes.** If `D b = r a` in the total complex of `H`, the Bockstein of
the class of the reduction `(1 ⊗ b_S)_S` of `b` is the class of `a`. -/
theorem bockstein_homologyπ {a b : (S : Finset ι) → C S} (hab : H.total b = r • a)
    (hb : (fun S ↦ (1 : R ⧸ Ideal.span {r}) ⊗ₜ[R] b S) ∈
      ker (H.baseChange (R ⧸ Ideal.span {r})).total) (ha : a ∈ ker H.total) :
    H.bockstein hr ((H.baseChange (R ⧸ Ideal.span {r})).total.homologyπ
        (H.baseChange (R ⧸ Ideal.span {r})).total_comp_total
        ⟨fun S ↦ (1 : R ⧸ Ideal.span {r}) ⊗ₜ[R] b S, hb⟩) =
      H.total.homologyπ H.total_comp_total ⟨a, ha⟩ := by
  have hb' := reduction_apply (r := r) b ▸ hb
  rw [show (⟨fun S ↦ (1 : R ⧸ Ideal.span {r}) ⊗ₜ[R] b S, hb⟩ :
      ker (H.baseChange (R ⧸ Ideal.span {r})).total) = ⟨_, hb'⟩ from
    Subtype.ext (reduction_apply b).symm]
  exact LinearMap.bockstein_homologyπ _ _ _ _ _ _ hab hb' ha

include hr in
/-- **Exactness at the source of the reduction.** A class of the homology of the total complex of
`H` reduces to zero modulo `r` exactly when it is divisible by `r`. -/
theorem exact_smul_homologyMap :
    Exact (r • · : H.total.homology H.total_comp_total → H.total.homology H.total_comp_total)
      (homologyMap ((piRight R (R ⧸ Ideal.span {r}) (R ⧸ Ideal.span {r}) C).toLinearMap ∘ₛₗ
          mkSemilinear R (R ⧸ Ideal.span {r}))
        H.total_comp_total (H.baseChange (R ⧸ Ideal.span {r})).total_comp_total
        (H.piRight_comp_mkSemilinear_comp_total (R ⧸ Ideal.span {r}))) :=
  LinearMap.exact_smul_homologyMap _ _ (IsSMulRegular.pi hr) surjective_reduction
    exact_smul_reduction _

/-- **Exactness at the reduced homology.** A class of the homology of the total complex of
`H.baseChange (R ⧸ (r))` is the reduction of a class of `H` exactly when its Bockstein vanishes. -/
theorem exact_homologyMap_bockstein :
    Exact (homologyMap ((piRight R (R ⧸ Ideal.span {r}) (R ⧸ Ideal.span {r}) C).toLinearMap ∘ₛₗ
          mkSemilinear R (R ⧸ Ideal.span {r}))
        H.total_comp_total (H.baseChange (R ⧸ Ideal.span {r})).total_comp_total
        (H.piRight_comp_mkSemilinear_comp_total (R ⧸ Ideal.span {r})))
      (H.bockstein hr) :=
  LinearMap.exact_homologyMap_bockstein _ _ _ _ _ _

/-- **Exactness at the target of the Bockstein map.** The Bocksteins are exactly the classes of the
homology of the total complex of `H` killed by `r`. -/
theorem exact_bockstein_smul :
    Exact (H.bockstein hr)
      (r • · : H.total.homology H.total_comp_total → H.total.homology H.total_comp_total) :=
  LinearMap.exact_bockstein_smul _ _ _ _ _ _

include hr in
/-- **Reduction modulo `r` commutes with homology exactly when there is no `r`-torsion.** Every
class of the homology of the total complex of `H.baseChange (R ⧸ (r))` is the reduction of a class
of `H` exactly when `r` acts injectively on the homology of the total complex of `H`. -/
theorem homologyMap_surjective_iff_isSMulRegular :
    Surjective (homologyMap
        ((piRight R (R ⧸ Ideal.span {r}) (R ⧸ Ideal.span {r}) C).toLinearMap ∘ₛₗ
          mkSemilinear R (R ⧸ Ideal.span {r}))
        H.total_comp_total (H.baseChange (R ⧸ Ideal.span {r})).total_comp_total
        (H.piRight_comp_mkSemilinear_comp_total (R ⧸ Ideal.span {r}))) ↔
      IsSMulRegular (H.total.homology H.total_comp_total) r :=
  LinearMap.homologyMap_surjective_iff_isSMulRegular _ _ (IsSMulRegular.pi hr)
    surjective_reduction exact_smul_reduction _

end Reduction

end TauCeti.ChainHypercube
