/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import TauCeti.Algebra.Homology.DG.Module.Right.Shift
public import TauCeti.Algebra.Homology.DG.Twisted.Functor

/-!
# Twisted complexes of shifted coefficients

Let `m` be a twisting cocycle on a finite set `P` of generators graded by `ind`, with values in a
differential graded algebra `A`, and let `M` be a DG right module over `A`. This file compares the
twisted complex `M ⊗ ⟨P⟩` (`TauCeti.TwistingCocycle.twistedCochainComplex`) of a shifted module
with the shifted twisted complex.

* **The shift.** For the shift `M[n]` of `TauCeti.DGRightModuleCat.shift`, with `M[n]ᵖ = Mᵖ⁺ⁿ`,
  differential `(-1)^n dM` and unchanged action, an element `α ⊗ x` of `M ⊗ ⟨P⟩` of total degree
  `k + n` has total degree `k` in `M[n] ⊗ ⟨P⟩`, and the twisted differential of `M[n]` is `(-1)^n`
  times that of `M` (`TauCeti.shiftPiEquiv_twistedDifferential`): the sign of `dM`
  is that of the shift, and the Koszul sign `(-1)^|α|` of the twisted term changes by `(-1)^n`
  with the degree. These are the degrees and the differential of the shift `(M ⊗ ⟨P⟩)[n]` of
  cochain complexes, so the identity of `P → M` is an isomorphism `M[n] ⊗ ⟨P⟩ ≅ (M ⊗ ⟨P⟩)[n]`
  (`TauCeti.TwistingCocycle.twistedCochainComplexShiftIso`), natural in `M`
  (`TauCeti.TwistingCocycle.twistedCochainComplexShiftNatIso`).
* **The right shift.** For the right shift `M ⊗ R[n]` of `TauCeti.DGRightModuleCat.rightShift`,
  with the unsigned differential and an element of `A` of degree `e` acting by `(-1)^(n e)` times
  its action on `M`, the identity of `P → M` is not in general a chain map to `(M ⊗ ⟨P⟩)[n]`:
  against the differential of the shifted complex, the term `dM α` of the twisted differential is
  off by the sign `(-1)^n` and the term `α · m x y` by `(-1)^(n e)`, with
  `e = ind y - ind x + 1`. The isomorphism
  `(M ⊗ R[n]) ⊗ ⟨P⟩ ≅ (M ⊗ ⟨P⟩)[n]` (`TauCeti.TwistingCocycle.twistedCochainComplexRightShiftIso`)
  multiplies the coefficient `α` of each generator by the Koszul factor `(-1)^(n p)`, where `p` is
  the degree of `α` in `M`
  (`TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexRightShiftIso_hom_f_apply`).
  It is the image of the exchange of suspensions `M ⊗ R[n] ≅ M[n]`
  (`TauCeti.DGRightModuleCat.rightShiftIsoShift`) under the functoriality in the coefficient
  module (`TauCeti.TwistingCocycle.twistedCochainComplexMapIso`), followed by the shift
  isomorphism, and it is natural in `M`
  (`TauCeti.TwistingCocycle.twistedCochainComplexRightShiftNatIso`).

A third shift moves the generators instead of the coefficients. For a grading `ind' = ind + c` of
the generators, the same matrix is a twisting cocycle for `ind'`
(`TauCeti.TwistingCocycle.regrade`), and its twisted complex `M ⊗ ⟨P, ind'⟩` is
`(M ⊗ ⟨P, ind⟩)[c]` (`TauCeti.TwistingCocycle.twistedCochainComplexRegradeIso`). The terms agree,
but the differential of the shifted complex carries the sign `(-1)^c`, so the isomorphism is the
identity of `P → M` times `(-1)^(c k)` in degree `k`
(`TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexRegradeIso_hom_f_apply`).

The regrading combines with a relabelling of the generators. Let `mP` and `mQ` be twisting cocycles
on finite sets `P` and `Q` of generators, and let `e : P ≃ Q` be a bijection carrying the entries of
`mP` to those of `mQ`. If `e` carries the grading of `P` to that of `Q` moved by a constant `c`,
that is `ind x = indQ (e x) + c`, then `M ⊗ ⟨P⟩ ≅ (M ⊗ ⟨Q⟩)[c]`, `α ⊗ x ↦ (-1)^(c k) α ⊗ e x` in
degree `k`, naturally in `M`
(`TauCeti.TwistingCocycle.twistedCochainComplexFunctorReindexIso`). This is the relabelling
`TauCeti.TwistingCocycle.twistedCochainComplexIsoOfEquiv` by a bijection preserving the grading,
followed by the regrading isomorphism. It applies when two sets of generators correspond under a
bijection that matches the cocycles and moves the grading by a constant, for example the
contractible one-periodic orbits of a small autonomous Hamiltonian and the critical points of a
Morse function.

On cohomology the first two give `Hᵏ(M[n] ⊗ ⟨P⟩) ≅ Hᵏ⁺ⁿ(M ⊗ ⟨P⟩)`
(`TauCeti.TwistingCocycle.twistedHomologyShiftIso`,
`TauCeti.TwistingCocycle.twistedHomologyRightShiftIso`).

The right shift is the shape of the tensor product `𝓕 ⊗ L[n]` of a DG local system with a
rank-one local system whose generator sits in homological degree `-n`: in the cohomological
grading of DG local systems, `TauCeti.RankOneLocalSystem.shiftedTensor` is `𝓕 ↦ (𝓕 ⊗ L) ⊗ R[-n]`.
So `twistedCochainComplexRightShiftIso` with shift `-n` identifies the twisted complex with
coefficients in `𝓕 ⊗ L[n]` with the twisted complex with coefficients in `𝓕 ⊗ L`, shifted by `n`
in the homological grading, through the Koszul factor `(-1)^(n p)` on a coefficient of homological
degree `p`. In the Viterbo isomorphism of Barraud, Damian, Humilière and Oancea the graded twist
is `η_gr = η₀[n]`, and this is the comparison of the twisted complexes with coefficients in
`𝓕 ⊗ η_gr` and in `𝓕 ⊗ η₀`, through the same map as the comparison of the coefficients
(`TauCeti.RankOneLocalSystem.shiftedTensorIsoShift`).

## Main definitions

* `TauCeti.TwistingCocycle.twistedCochainComplexShiftIso`: `M[n] ⊗ ⟨P⟩ ≅ (M ⊗ ⟨P⟩)[n]`.
* `TauCeti.TwistingCocycle.twistedCochainComplexRightShiftIso`:
  `(M ⊗ R[n]) ⊗ ⟨P⟩ ≅ (M ⊗ ⟨P⟩)[n]`.
* `TauCeti.TwistingCocycle.twistedCochainComplexRegradeIso`: `M ⊗ ⟨P, ind + c⟩ ≅ (M ⊗ ⟨P, ind⟩)[c]`.
* `TauCeti.TwistingCocycle.twistedCochainComplexReindexIso`: `M ⊗ ⟨P⟩ ≅ (M ⊗ ⟨Q⟩)[c]` for a
  bijection `P ≃ Q` of generators moving the grading by `c`; as a natural isomorphism of functors of
  `M`, `TauCeti.TwistingCocycle.twistedCochainComplexFunctorReindexIso`.
* `TauCeti.TwistingCocycle.twistedHomologyShiftIso`,
  `TauCeti.TwistingCocycle.twistedHomologyRightShiftIso`: the isomorphisms on cohomology.

## Main results

* `TauCeti.TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexShiftIso_hom_f_apply`:
  the shift isomorphism is the identity of `P → M`.
* `TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexRightShiftIso_hom_f_apply`:
  the right-shift isomorphism multiplies each coefficient of degree `p` by `(-1)^(n p)`.
* `TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexRegradeIso_hom_f_apply`:
  the regrading isomorphism is the identity of `P → M` times `(-1)^(c k)` in degree `k`.
* `TauCeti.TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexReindexIso_hom_f_apply`:
  the reindexing isomorphism relabels the coefficients, up to the sign `(-1)^(c k)` in degree `k`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §§1.4, 1.5 and 4.1.
-/

public section

open CategoryTheory MulOpposite

namespace TauCeti

universe uR uA uM uP

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {P : Type uP} {ind : P → ℤ}
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}

/-! ### The shift on `P → M` -/

section ShiftPi

variable (M : DGRightModuleCat.{uR, uA, uM} h) (n : ℤ)

/-- The identification of `P → M[n]` with `P → M`, the identity of the underlying elements. -/
noncomputable def DGRightModuleCat.shiftPiEquiv : (P → M.shift n) ≃ₗ[R] (P → M) :=
  LinearEquiv.piCongrRight fun _ ↦ (M.shiftEquiv n).restrictScalars R

@[simp]
theorem DGRightModuleCat.shiftPiEquiv_apply (g : P → M.shift n) (x : P) :
    M.shiftPiEquiv n g x = M.shiftEquiv n (g x) :=
  (rfl)

@[simp]
theorem DGRightModuleCat.shiftPiEquiv_symm_apply (g : P → M) (x : P) :
    (M.shiftPiEquiv n).symm g x = (M.shiftEquiv n).symm (g x) :=
  (rfl)

/-- An element of `P → M` has total degree `k` in `M[n] ⊗ ⟨P⟩` exactly when it has total degree
`k + n` in `M ⊗ ⟨P⟩`. -/
theorem map_twistedTotalGrading_shiftPiEquiv (k : ℤ) :
    (twistedTotalGrading (M.shift n).grading ind k).map (M.shiftPiEquiv (P := P) n).toLinearMap =
      twistedTotalGrading M.grading ind (k + n) := by
  ext g
  rw [Submodule.mem_map_equiv, mem_twistedTotalGrading_iff, mem_twistedTotalGrading_iff]
  refine forall_congr' fun x ↦ ?_
  rw [← M.shiftEquiv_mem_grading_iff n, add_right_comm, DGRightModuleCat.shiftPiEquiv_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- **The twisted differential of `M[n]` is `(-1)^n` times that of `M`**, for any matrix: the
differential of `M[n]` is `(-1)^n dM`, and the Koszul sign of an element of `M[n]` differs from its
sign in `M` by `(-1)^n`. -/
theorem shiftPiEquiv_twistedDifferential [Fintype P] (m : P → P → A) (g : P → M.shift n) :
    M.shiftPiEquiv n (twistedDifferential m (M.shift n).grading (M.shift n).differential g) =
      n.negOnePow • twistedDifferential m M.grading M.differential (M.shiftPiEquiv n g) := by
  funext y
  simp only [DGRightModuleCat.shiftPiEquiv_apply, twistedDifferential_apply, map_add, map_sum,
    M.shiftEquiv_differential, Pi.smul_apply, smul_add, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [LinearEquiv.map_smul, M.shiftEquiv_koszulTwist, one_mul, smul_comm]

end ShiftPi

namespace TwistingCocycle

variable [Fintype P] (m : TwistingCocycle 𝒜 d P ind)

/-! ### The shift `M[n]` -/

section Shift

variable (M : DGRightModuleCat.{uR, uA, uM} h) (n : ℤ)

/-- The degree-`k` part of the isomorphism `M[n] ⊗ ⟨P⟩ ≅ (M ⊗ ⟨P⟩)[n]`. -/
private noncomputable def twistedCochainComplexShiftXEquiv (k : ℤ) :
    (m.twistedCochainComplex (M.shift n).differential (M.shift n).isDGRightModule).X k ≃ₗ[R]
      ((m.twistedCochainComplex M.differential M.isDGRightModule)⟦n⟧).X k :=
  (twistedCochainComplexXEquiv m.mem_graded m.twisting (M.shift n).isDGRightModule k).trans <|
    ((M.shiftPiEquiv n).ofSubmodules _ _ (map_twistedTotalGrading_shiftPiEquiv M n k)).trans
      (twistedCochainComplexXEquiv m.mem_graded m.twisting M.isDGRightModule (k + n)).symm

/-- The degree-`k` part of the shift isomorphism is the identity of the underlying elements. -/
private theorem twistedCochainComplexXEquiv_twistedCochainComplexShiftXEquiv (k : ℤ)
    (g : (m.twistedCochainComplex (M.shift n).differential (M.shift n).isDGRightModule).X k) :
    (twistedCochainComplexXEquiv m.mem_graded m.twisting M.isDGRightModule (k + n)
        (m.twistedCochainComplexShiftXEquiv M n k g) : P → M) =
      M.shiftPiEquiv n
        (twistedCochainComplexXEquiv m.mem_graded m.twisting (M.shift n).isDGRightModule k g) := by
  simp [twistedCochainComplexShiftXEquiv]

/-- **The twisted complex of a shifted module is the shifted twisted complex**:
`M[n] ⊗ ⟨P⟩ ≅ (M ⊗ ⟨P⟩)[n]`, through the identity of `P → M`. -/
noncomputable def twistedCochainComplexShiftIso :
    m.twistedCochainComplex (M.shift n).differential (M.shift n).isDGRightModule ≅
      (m.twistedCochainComplex M.differential M.isDGRightModule)⟦n⟧ :=
  HomologicalComplex.Hom.isoOfComponents
    (fun k ↦ (m.twistedCochainComplexShiftXEquiv M n k).toModuleIso) fun i j hij ↦ by
      obtain rfl : i + 1 = j := hij
      ext g
      apply (twistedCochainComplexXEquiv m.mem_graded m.twisting M.isDGRightModule
        (i + 1 + n)).injective
      apply Subtype.ext
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_hom,
        ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap, CochainComplex.shiftFunctor_obj_d',
        Units.smul_def, ModuleCat.hom_zsmul, LinearMap.smul_apply]
      rw [map_zsmul, Submodule.coe_smul_of_tower,
        twistedCochainComplexXEquiv_d_of_add_one_eq m.mem_graded m.twisting M.isDGRightModule
          (by ring),
        twistedCochainComplexXEquiv_twistedCochainComplexShiftXEquiv,
        twistedCochainComplexXEquiv_twistedCochainComplexShiftXEquiv,
        twistedCochainComplexXEquiv_d, shiftPiEquiv_twistedDifferential, Units.smul_def]

/-- The shift isomorphism is the identity of the underlying elements of `P → M`. -/
theorem twistedCochainComplexXEquiv_twistedCochainComplexShiftIso_hom_f_apply (k : ℤ)
    (g : (m.twistedCochainComplex (M.shift n).differential (M.shift n).isDGRightModule).X k) :
    (twistedCochainComplexXEquiv m.mem_graded m.twisting M.isDGRightModule (k + n)
        (((m.twistedCochainComplexShiftIso M n).hom.f k).hom g) : P → M) =
      M.shiftPiEquiv n
        (twistedCochainComplexXEquiv m.mem_graded m.twisting (M.shift n).isDGRightModule k g) :=
  m.twistedCochainComplexXEquiv_twistedCochainComplexShiftXEquiv M n k g

/-- The inverse of the shift isomorphism is again the identity of the underlying elements. -/
theorem twistedCochainComplexXEquiv_twistedCochainComplexShiftIso_inv_f_apply (k : ℤ)
    (g : ((m.twistedCochainComplex M.differential M.isDGRightModule)⟦n⟧).X k) :
    (twistedCochainComplexXEquiv m.mem_graded m.twisting (M.shift n).isDGRightModule k
        (((m.twistedCochainComplexShiftIso M n).inv.f k).hom g) : P → M.shift n) =
      (M.shiftPiEquiv n).symm
        (twistedCochainComplexXEquiv m.mem_graded m.twisting M.isDGRightModule (k + n) g) := by
  rw [LinearEquiv.eq_symm_apply,
    ← twistedCochainComplexXEquiv_twistedCochainComplexShiftIso_hom_f_apply, ← LinearMap.comp_apply,
    ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f,
    ModuleCat.hom_id, LinearMap.id_apply]

/-- Two maps into the shifted twisted complex `(M ⊗ ⟨P⟩)[n]` agree when they agree on the
coefficients of every generator, read in total degree `k + n` of `M ⊗ ⟨P⟩`. -/
theorem twistedCochainComplex_shift_hom_ext {K : CochainComplex (ModuleCat.{max uP uM} R) ℤ}
    {φ ψ : K ⟶ (m.twistedCochainComplex M.differential M.isDGRightModule)⟦n⟧}
    (H : ∀ k g,
      (twistedCochainComplexXEquiv m.mem_graded m.twisting M.isDGRightModule (k + n)
          ((φ.f k).hom g) : P → M) =
        twistedCochainComplexXEquiv m.mem_graded m.twisting M.isDGRightModule (k + n)
          ((ψ.f k).hom g)) : φ = ψ := by
  ext k g
  exact (twistedCochainComplexXEquiv m.mem_graded m.twisting M.isDGRightModule (k + n)).injective
    (Subtype.ext (H k g))

variable (h) in
/-- The isomorphisms `M[n] ⊗ ⟨P⟩ ≅ (M ⊗ ⟨P⟩)[n]` are natural in `M`. -/
noncomputable def twistedCochainComplexShiftNatIso :
    DGRightModuleCat.shiftFunctor n ⋙ m.twistedCochainComplexFunctor h ≅
      m.twistedCochainComplexFunctor h ⋙ CategoryTheory.shiftFunctor _ n :=
  NatIso.ofComponents (fun M ↦ m.twistedCochainComplexShiftIso M n) fun {M N} f ↦ by
    -- Unfold the functors, so that their objects are the twisted complexes themselves.
    dsimp only [Functor.comp_obj, Functor.comp_map, twistedCochainComplexFunctor]
    refine m.twistedCochainComplex_shift_hom_ext N n fun k g ↦ funext fun x ↦ ?_
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      CochainComplex.shiftFunctor_map_f']
    rw [twistedCochainComplexXEquiv_twistedCochainComplexShiftIso_hom_f_apply,
      DGRightModuleCat.shiftPiEquiv_apply,
      twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply_apply,
      twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply_apply,
      twistedCochainComplexXEquiv_twistedCochainComplexShiftIso_hom_f_apply,
      DGRightModuleCat.shiftPiEquiv_apply, DGRightModuleCat.shiftEquiv_shiftFunctor_map]

/-- The component of `twistedCochainComplexShiftNatIso` at `M` is
`twistedCochainComplexShiftIso`. -/
@[simp]
theorem twistedCochainComplexShiftNatIso_app :
    (m.twistedCochainComplexShiftNatIso h n).app M = m.twistedCochainComplexShiftIso M n :=
  (rfl)

/-- On cohomology, `Hᵏ(M[n] ⊗ ⟨P⟩) ≅ Hᵏ⁺ⁿ(M ⊗ ⟨P⟩)`. -/
noncomputable def twistedHomologyShiftIso (k k' : ℤ) (hk : n + k = k') :
    (m.twistedCochainComplex (M.shift n).differential (M.shift n).isDGRightModule).homology k ≅
      (m.twistedCochainComplex M.differential M.isDGRightModule).homology k' :=
  (HomologicalComplex.homologyFunctor _ _ k).mapIso (m.twistedCochainComplexShiftIso M n) ≪≫
    (CochainComplex.ShiftSequence.shiftIso _ n k k' hk).app _

end Shift

/-! ### The right shift `M ⊗ R[n]` -/

section RightShift

variable (M : DGRightModuleCat.{uR, uA, uM} h) (n : ℤ)

/-- **The twisted complex of a right-shifted module is the shifted twisted complex**:
`(M ⊗ R[n]) ⊗ ⟨P⟩ ≅ (M ⊗ ⟨P⟩)[n]`, multiplying the coefficient of each generator by the Koszul
sign of exchanging the two suspensions
(`twistedCochainComplexXEquiv_twistedCochainComplexRightShiftIso_hom_f_apply`). -/
noncomputable def twistedCochainComplexRightShiftIso :
    m.twistedCochainComplex (M.rightShift n).differential (M.rightShift n).isDGRightModule ≅
      (m.twistedCochainComplex M.differential M.isDGRightModule)⟦n⟧ :=
  m.twistedCochainComplexMapIso (M.rightShiftIsoShift n) ≪≫ m.twistedCochainComplexShiftIso M n

/-- **The Koszul factor of the right-shift isomorphism**: it multiplies the coefficient `α` of each
generator by `(-1)^(n p)` on the part of degree `p` of `α` in `M`, the Koszul twist of
parameter `n`. -/
theorem twistedCochainComplexXEquiv_twistedCochainComplexRightShiftIso_hom_f_apply (k : ℤ)
    (g : (m.twistedCochainComplex (M.rightShift n).differential
      (M.rightShift n).isDGRightModule).X k) (x : P) :
    (twistedCochainComplexXEquiv m.mem_graded m.twisting M.isDGRightModule (k + n)
        (((m.twistedCochainComplexRightShiftIso M n).hom.f k).hom g) : P → M) x =
      (InternalGrading.ofDecomposition M.grading).koszulTwist n
        (M.rightShiftEquiv n ((twistedCochainComplexXEquiv m.mem_graded m.twisting
          (M.rightShift n).isDGRightModule k g : P → M.rightShift n) x)) := by
  simp only [twistedCochainComplexRightShiftIso, Iso.trans_hom, twistedCochainComplexMapIso_hom,
    HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [twistedCochainComplexXEquiv_twistedCochainComplexShiftIso_hom_f_apply]
  simp [-twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply]

/-- The inverse of the right-shift isomorphism is again the Koszul twist of parameter `n`: read in
`M`, it multiplies the coefficient `α` of each generator by `(-1)^(n p)` on the part of degree `p`
of `α`. -/
theorem twistedCochainComplexXEquiv_twistedCochainComplexRightShiftIso_inv_f_apply (k : ℤ)
    (g : ((m.twistedCochainComplex M.differential M.isDGRightModule)⟦n⟧).X k) (x : P) :
    M.rightShiftEquiv n ((twistedCochainComplexXEquiv m.mem_graded m.twisting
        (M.rightShift n).isDGRightModule k
        (((m.twistedCochainComplexRightShiftIso M n).inv.f k).hom g) : P → M.rightShift n) x) =
      (InternalGrading.ofDecomposition M.grading).koszulTwist n
        ((twistedCochainComplexXEquiv m.mem_graded m.twisting M.isDGRightModule (k + n) g :
          P → M) x) := by
  simp only [twistedCochainComplexRightShiftIso, Iso.trans_inv, twistedCochainComplexMapIso_inv,
    HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply_apply,
    twistedCochainComplexXEquiv_twistedCochainComplexShiftIso_inv_f_apply,
    DGRightModuleCat.shiftPiEquiv_symm_apply,
    DGRightModuleCat.rightShiftEquiv_rightShiftIsoShift_inv_apply, LinearEquiv.apply_symm_apply]

variable (h) in
/-- The isomorphisms `(M ⊗ R[n]) ⊗ ⟨P⟩ ≅ (M ⊗ ⟨P⟩)[n]` are natural in `M`. -/
noncomputable def twistedCochainComplexRightShiftNatIso :
    DGRightModuleCat.rightShiftFunctor n ⋙ m.twistedCochainComplexFunctor h ≅
      m.twistedCochainComplexFunctor h ⋙ CategoryTheory.shiftFunctor _ n :=
  NatIso.ofComponents (fun M ↦ m.twistedCochainComplexRightShiftIso M n) fun {M N} f ↦ by
    -- Unfold the functors, so that their objects are the twisted complexes themselves.
    dsimp only [Functor.comp_obj, Functor.comp_map, twistedCochainComplexFunctor]
    refine m.twistedCochainComplex_shift_hom_ext N n fun k g ↦ funext fun x ↦ ?_
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      CochainComplex.shiftFunctor_map_f']
    rw [twistedCochainComplexXEquiv_twistedCochainComplexRightShiftIso_hom_f_apply,
      twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply_apply,
      twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply_apply,
      twistedCochainComplexXEquiv_twistedCochainComplexRightShiftIso_hom_f_apply,
      DGRightModuleCat.rightShiftEquiv_rightShiftFunctor_map, DGRightModuleHom.map_koszulTwist]

/-- The component of `twistedCochainComplexRightShiftNatIso` at `M` is
`twistedCochainComplexRightShiftIso`. -/
@[simp]
theorem twistedCochainComplexRightShiftNatIso_app :
    (m.twistedCochainComplexRightShiftNatIso h n).app M =
      m.twistedCochainComplexRightShiftIso M n :=
  (rfl)

/-- On cohomology, `Hᵏ((M ⊗ R[n]) ⊗ ⟨P⟩) ≅ Hᵏ⁺ⁿ(M ⊗ ⟨P⟩)`. -/
noncomputable def twistedHomologyRightShiftIso (k k' : ℤ) (hk : n + k = k') :
    (m.twistedCochainComplex (M.rightShift n).differential
        (M.rightShift n).isDGRightModule).homology k ≅
      (m.twistedCochainComplex M.differential M.isDGRightModule).homology k' :=
  (HomologicalComplex.homologyFunctor _ _ k).mapIso (m.twistedCochainComplexRightShiftIso M n) ≪≫
    (CochainComplex.ShiftSequence.shiftIso _ n k k' hk).app _

end RightShift

/-! ### Regrading the generators -/

section Regrade

variable (M : DGRightModuleCat.{uR, uA, uM} h) {ind' : P → ℤ} (c : ℤ)
  (hc : ∀ x, ind' x = ind x + c)

/-- The degree-`k` part of the isomorphism `M ⊗ ⟨P, ind + c⟩ ≅ (M ⊗ ⟨P, ind⟩)[c]`: the identity of
`P → M` times the sign `(-1)^(c k)`. -/
private noncomputable def twistedCochainComplexRegradeXEquiv (k : ℤ) :
    ((m.regrade c hc).twistedCochainComplex M.differential M.isDGRightModule).X k ≃ₗ[R]
      ((m.twistedCochainComplex M.differential M.isDGRightModule)⟦c⟧).X k :=
  (twistedCochainComplexXEquiv (m.regrade c hc).mem_graded (m.regrade c hc).twisting
    M.isDGRightModule k).trans <|
    (LinearEquiv.ofEq _ _ (twistedTotalGrading_eq_of_add hc k)).trans <|
      (twistedCochainComplexXEquiv m.mem_graded m.twisting M.isDGRightModule (k + c)).symm.trans
        (LinearEquiv.smulOfUnit (Units.map (Int.castRingHom R).toMonoidHom (c * k).negOnePow))

/-- The degree-`k` part of the regrading isomorphism is the identity of the underlying elements,
times `(-1)^(c k)`. -/
private theorem twistedCochainComplexXEquiv_twistedCochainComplexRegradeXEquiv (k : ℤ)
    (g : ((m.regrade c hc).twistedCochainComplex M.differential M.isDGRightModule).X k) :
    (twistedCochainComplexXEquiv m.mem_graded m.twisting M.isDGRightModule (k + c)
        (m.twistedCochainComplexRegradeXEquiv M c hc k g) : P → M) =
      (c * k).negOnePow • (twistedCochainComplexXEquiv (m.regrade c hc).mem_graded
        (m.regrade c hc).twisting M.isDGRightModule k g : P → M) := by
  simp [twistedCochainComplexRegradeXEquiv, LinearEquiv.smulOfUnit, Units.smul_def,
    ← Int.cast_smul_eq_zsmul R]

/-- **Regrading the generators shifts the twisted complex**: for `ind' = ind + c`, the twisted
complex `M ⊗ ⟨P, ind'⟩` of the regraded cocycle (`TauCeti.TwistingCocycle.regrade`) is the shift
`(M ⊗ ⟨P, ind⟩)[c]`, through the identity of `P → M` times `(-1)^(c k)` in degree `k`. The sign
matches the differential `(-1)^c D` of the shifted complex with the twisted differential `D`
of the regraded one. -/
noncomputable def twistedCochainComplexRegradeIso :
    (m.regrade c hc).twistedCochainComplex M.differential M.isDGRightModule ≅
      (m.twistedCochainComplex M.differential M.isDGRightModule)⟦c⟧ :=
  HomologicalComplex.Hom.isoOfComponents
    (fun k ↦ (m.twistedCochainComplexRegradeXEquiv M c hc k).toModuleIso) fun i j hij ↦ by
      obtain rfl : i + 1 = j := hij
      ext g
      apply (twistedCochainComplexXEquiv m.mem_graded m.twisting M.isDGRightModule
        (i + 1 + c)).injective
      apply Subtype.ext
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_hom,
        ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap, CochainComplex.shiftFunctor_obj_d',
        Units.smul_def, ModuleCat.hom_zsmul, LinearMap.smul_apply]
      rw [map_zsmul, Submodule.coe_smul_of_tower,
        twistedCochainComplexXEquiv_d_of_add_one_eq m.mem_graded m.twisting M.isDGRightModule
          (by ring),
        twistedCochainComplexXEquiv_twistedCochainComplexRegradeXEquiv,
        twistedCochainComplexXEquiv_twistedCochainComplexRegradeXEquiv,
        twistedCochainComplexXEquiv_d]
      -- The sign `(-1)^c` of the shifted differential and the sign in degree `i` combine into the
      -- sign in degree `i + 1`.
      have hsign : (c * (i + 1)).negOnePow = c.negOnePow * (c * i).negOnePow := by
        rw [mul_add, mul_one, Int.negOnePow_add, mul_comm]
      -- The regraded cocycle has the same matrix, so the same twisted differential.
      simp [hsign, mul_smul, Units.smul_def]

/-- The regrading isomorphism is the identity of the underlying elements of `P → M`, times the sign
`(-1)^(c k)` in degree `k`. -/
theorem twistedCochainComplexXEquiv_twistedCochainComplexRegradeIso_hom_f_apply (k : ℤ)
    (g : ((m.regrade c hc).twistedCochainComplex M.differential M.isDGRightModule).X k) :
    (twistedCochainComplexXEquiv m.mem_graded m.twisting M.isDGRightModule (k + c)
        (((m.twistedCochainComplexRegradeIso M c hc).hom.f k).hom g) : P → M) =
      (c * k).negOnePow • (twistedCochainComplexXEquiv (m.regrade c hc).mem_graded
        (m.regrade c hc).twisting M.isDGRightModule k g : P → M) :=
  m.twistedCochainComplexXEquiv_twistedCochainComplexRegradeXEquiv M c hc k g

/-- The inverse of the regrading isomorphism is again the identity of the underlying elements of
`P → M`, times the sign `(-1)^(c k)` in degree `k`. -/
theorem twistedCochainComplexXEquiv_twistedCochainComplexRegradeIso_inv_f_apply (k : ℤ)
    (g : ((m.twistedCochainComplex M.differential M.isDGRightModule)⟦c⟧).X k) :
    (twistedCochainComplexXEquiv (m.regrade c hc).mem_graded (m.regrade c hc).twisting
        M.isDGRightModule k (((m.twistedCochainComplexRegradeIso M c hc).inv.f k).hom g) :
          P → M) =
      (c * k).negOnePow • (twistedCochainComplexXEquiv m.mem_graded m.twisting M.isDGRightModule
        (k + c) g : P → M) := by
  -- The inverse is the inverse of the degreewise equivalence, which undoes the sign.
  have h := m.twistedCochainComplexXEquiv_twistedCochainComplexRegradeXEquiv M c hc k
    ((m.twistedCochainComplexRegradeXEquiv M c hc k).symm g)
  rw [LinearEquiv.apply_symm_apply] at h
  simp only [twistedCochainComplexRegradeIso, HomologicalComplex.Hom.isoOfComponents_inv_f,
    LinearEquiv.toModuleIso_inv, ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap]
  rw [h, smul_smul, Int.units_mul_self, one_smul]

end Regrade

/-! ### Reindexing and regrading the generators -/

section Reindex

variable {Q : Type uP} {indQ : Q → ℤ} [Fintype Q]
  {mP : TwistingCocycle 𝒜 d P ind} {mQ : TwistingCocycle 𝒜 d Q indQ}
  (e : P ≃ Q) (c : ℤ) (hind : ∀ x, ind x = indQ (e x) + c)
  (hm : ∀ x y, mQ.m (e x) (e y) = mP.m x y)

/-- **Reindexing and regrading the generators of a twisted complex.** If the bijection `e : P ≃ Q`
carries the entries of `mP` to those of `mQ`, and the grading of `P` to that of `Q` moved by the
constant `c`, the twisted complex of `mP` is that of `mQ` shifted by `c`, through
`α ⊗ x ↦ (-1)^(c k) α ⊗ e x` in degree `k`. -/
noncomputable def twistedCochainComplexReindexIso (M : DGRightModuleCat.{uR, uA, uM} h) :
    mP.twistedCochainComplex M.differential M.isDGRightModule ≅
      (mQ.twistedCochainComplex M.differential M.isDGRightModule)⟦c⟧ :=
  letI := Classical.decEq P
  letI := Classical.decEq Q
  twistedCochainComplexIsoOfEquiv (mQ := mQ.regrade c fun _ ↦ rfl) e (fun x ↦ (hind x).symm)
      (fun x y ↦ by rw [regrade_m, hm]) M.isDGRightModule ≪≫
    mQ.twistedCochainComplexRegradeIso M c fun _ ↦ rfl

/-- The reindexing isomorphism relabels the coefficients: in degree `k`, a family `g` on `P` is sent
to the family `(-1)^(c k) g ∘ e⁻¹` on `Q`. -/
theorem twistedCochainComplexXEquiv_twistedCochainComplexReindexIso_hom_f_apply
    (M : DGRightModuleCat.{uR, uA, uM} h) (k : ℤ)
    (g : (mP.twistedCochainComplex M.differential M.isDGRightModule).X k) :
    (twistedCochainComplexXEquiv mQ.mem_graded mQ.twisting M.isDGRightModule (k + c)
        (((twistedCochainComplexReindexIso e c hind hm M).hom.f k).hom g) : Q → M) =
      (c * k).negOnePow • ((twistedCochainComplexXEquiv mP.mem_graded mP.twisting M.isDGRightModule
        k g : P → M) ∘ e.symm) := by
  classical
  simp only [twistedCochainComplexReindexIso, Iso.trans_hom, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, LinearMap.comp_apply,
    twistedCochainComplexXEquiv_twistedCochainComplexRegradeIso_hom_f_apply]
  congr 1
  convert twistedCochainComplexXEquiv_twistedCochainComplexIsoOfEquiv_hom_f_apply
    (mQ := mQ.regrade c fun _ ↦ rfl) e (fun x ↦ (hind x).symm)
    (fun x y ↦ by rw [regrade_m, hm]) M.isDGRightModule k g

/-- The inverse of the reindexing isomorphism relabels the coefficients back: in degree `k`, a
family `g` on `Q` is sent to the family `(-1)^(c k) g ∘ e` on `P`. -/
theorem twistedCochainComplexXEquiv_twistedCochainComplexReindexIso_inv_f_apply
    (M : DGRightModuleCat.{uR, uA, uM} h) (k : ℤ)
    (g : ((mQ.twistedCochainComplex M.differential M.isDGRightModule)⟦c⟧).X k) :
    (twistedCochainComplexXEquiv mP.mem_graded mP.twisting M.isDGRightModule k
        (((twistedCochainComplexReindexIso e c hind hm M).inv.f k).hom g) : P → M) =
      (c * k).negOnePow • ((twistedCochainComplexXEquiv mQ.mem_graded mQ.twisting M.isDGRightModule
        (k + c) g : Q → M) ∘ e) := by
  have hcancel := congrArg (fun f ↦ (f.f k).hom g)
    (twistedCochainComplexReindexIso e c hind hm M).inv_hom_id
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply] at hcancel
  have hg := twistedCochainComplexXEquiv_twistedCochainComplexReindexIso_hom_f_apply e c hind hm M k
    (((twistedCochainComplexReindexIso e c hind hm M).inv.f k).hom g)
  rw [hcancel] at hg
  rw [hg]
  ext x
  simp [smul_smul]

/-- **The reindexing isomorphisms are natural in the module.** -/
@[reassoc]
theorem twistedCochainComplexReindexIso_hom_naturality {M N : DGRightModuleCat.{uR, uA, uM} h}
    (f : M ⟶ N) :
    mP.twistedCochainComplexMap M.isDGRightModule N.isDGRightModule f ≫
        (twistedCochainComplexReindexIso e c hind hm N).hom =
      (twistedCochainComplexReindexIso e c hind hm M).hom ≫
        (mQ.twistedCochainComplexMap M.isDGRightModule N.isDGRightModule f)⟦c⟧' := by
  refine mQ.twistedCochainComplex_shift_hom_ext N c fun k g ↦ funext fun y ↦ ?_
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    CochainComplex.shiftFunctor_map_f']
  rw [twistedCochainComplexXEquiv_twistedCochainComplexReindexIso_hom_f_apply,
    twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply_apply,
    twistedCochainComplexXEquiv_twistedCochainComplexReindexIso_hom_f_apply]
  simp [Units.smul_def]

/-- **The reindexing isomorphisms as an isomorphism of functors**: if `e : P ≃ Q` carries the
entries of `mP` to those of `mQ`, and the grading of `P` to that of `Q` moved by `c`, then
`M ↦ M ⊗ ⟨P⟩` is `M ↦ (M ⊗ ⟨Q⟩)[c]`. -/
noncomputable def twistedCochainComplexFunctorReindexIso :
    mP.twistedCochainComplexFunctor.{uR, uA, uM} h ≅
      mQ.twistedCochainComplexFunctor h ⋙ shiftFunctor _ c :=
  NatIso.ofComponents (twistedCochainComplexReindexIso e c hind hm) fun f ↦
    twistedCochainComplexReindexIso_hom_naturality e c hind hm f

/-- The component of `twistedCochainComplexFunctorReindexIso` at `M` is
`twistedCochainComplexReindexIso`. -/
@[simp]
theorem twistedCochainComplexFunctorReindexIso_app (M : DGRightModuleCat.{uR, uA, uM} h) :
    (twistedCochainComplexFunctorReindexIso e c hind hm).app M =
      twistedCochainComplexReindexIso e c hind hm M :=
  (rfl)

end Reindex

end TwistingCocycle

end TauCeti
