/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
public import TauCeti.AlgebraicGeometry.Fibers.BaseChange
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# Cohomology of fibres under arbitrary base change

The residue-field fibre of a base-changed family is the extension of the original fibre
along the induced map of residue fields. Thus its quasi-coherent cohomology is the scalar
extension of the original fibre cohomology, in every degree. The base change of the family
need not be flat. Quasi-compactness and quasi-separatedness suffice for the family.

The comparison uses the existing scheme-module cohomology and its canonical residue-field
actions. It does not assert the higher-direct-image sheaf base-change theorem.

Two special cases identify the fibre cohomology with more familiar groups. Over the spectrum
of a field `K`, the fibre at the unique point has the same finrank as the cohomology of the
family itself over `K`. Over `Spec R`, the fibre at a prime `p` has the same finrank as the
cohomology of the pullback along `Spec κ(p) ⟶ Spec R`. This is the form used by the affine
semicontinuity theorems.

## References

* The Stacks Project, Lemma 30.5.2 (tag 02KH).
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Scheme.Modules TensorProduct
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

variable {X X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'}
  {g : S' ⟶ S} {g' : X' ⟶ X}

namespace AlgebraicGeometry.Scheme.Modules

/-- The natural-valued finrank of cohomology on a scheme-theoretic fibre. It is zero for
cohomology that is not finite-dimensional, and agrees with its usual dimension when it is
finite-dimensional. -/
def fiberCohomologyFinrank (M : X.Modules) (f : X ⟶ S) (n : ℕ) (s : S) : ℕ :=
  letI := f.fiberOverSpecResidueField s
  Module.finrank (S.residueField s)
    (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj M) n)

/-- The fibre cohomology finrank uses the canonical residue-field action on the pulled-back
sheaf. -/
theorem fiberCohomologyFinrank_def (M : X.Modules) (f : X ⟶ S) (n : ℕ) (s : S) :
    fiberCohomologyFinrank M f n s =
      letI := f.fiberOverSpecResidueField s
      Module.finrank (S.residueField s)
        (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj M) n) := by rfl

/-- Isomorphic coefficient sheaves have the same fibre cohomology finranks. -/
theorem fiberCohomologyFinrank_congr {M N : X.Modules} (e : M ≅ N) (f : X ⟶ S) (n : ℕ) :
    fiberCohomologyFinrank M f n = fiberCohomologyFinrank N f n := by
  funext s
  let := f.fiberOverSpecResidueField s
  exact finrank_cohomology_congr _ ((Scheme.Modules.pullback (f.fiberι s)).mapIso e) n

end AlgebraicGeometry.Scheme.Modules

namespace CategoryTheory.CommSq

/-- Pulling the coefficient sheaf to the new fibre in either order gives the same sheaf. -/
def fiberBaseChangeCoefficientIso (H : CommSq g' f' f g) (M : X.Modules) (s' : S') :
    (Scheme.Modules.pullback (fiberBaseChangeMap H s')).obj
        ((Scheme.Modules.pullback (f.fiberι (g s'))).obj M) ≅
      (Scheme.Modules.pullback (f'.fiberι s')).obj ((Scheme.Modules.pullback g').obj M) :=
  (pullbackComp _ _).app M ≪≫
    (pullbackCongr (fiberBaseChangeMap_comp_fiberι H s')).app M ≪≫
    ((pullbackComp _ _).app M).symm

/-- The coefficient comparison is the composite of pullback composition and congruence maps. -/
theorem fiberBaseChangeCoefficientIso_hom (H : CommSq g' f' f g) (M : X.Modules) (s' : S') :
    (fiberBaseChangeCoefficientIso H M s').hom =
      ((pullbackComp (fiberBaseChangeMap H s') (f.fiberι (g s'))).app M).hom ≫
        ((pullbackCongr (fiberBaseChangeMap_comp_fiberι H s')).app M).hom ≫
        ((pullbackComp (f'.fiberι s') g').app M).inv := by rfl

end CategoryTheory.CommSq

namespace CategoryTheory.IsPullback

/-- **Fibre cohomology under arbitrary base change.** The canonical scalar extension of
`Hⁿ(X_s, M_s)` is `Hⁿ(X'_{s'}, (g'^* M)_{s'})`. The base map `g` need not be flat. -/
def fiberCohomologyBaseChangeLinearEquiv (H : IsPullback g' f' f g)
    (M : X.Modules) (n : ℕ) (s' : S')
    [CompactSpace (f.fiber (g s'))] [QuasiSeparatedSpace (f.fiber (g s'))]
    [((Scheme.Modules.pullback (f.fiberι (g s'))).obj M).IsQuasicoherent] :
    letI := f.fiberOverSpecResidueField (g s')
    letI := f'.fiberOverSpecResidueField s'
    letI : Algebra (S.residueField (g s')) (S'.residueField s') :=
      (g.residueFieldMap s').hom.toAlgebra
    S'.residueField s' ⊗[S.residueField (g s')]
        Cohomology ((Scheme.Modules.pullback (f.fiberι (g s'))).obj M) n ≃ₗ[S'.residueField s']
      Cohomology ((Scheme.Modules.pullback (f'.fiberι s')).obj
        ((Scheme.Modules.pullback g').obj M)) n := by
  letI := f.fiberOverSpecResidueField (g s')
  letI := f'.fiberOverSpecResidueField s'
  letI : Algebra (S.residueField (g s')) (S'.residueField s') :=
    (g.residueFieldMap s').hom.toAlgebra
  exact (cohomologyBaseChangeLinearEquiv
    (R := S.residueField (g s')) (R' := S'.residueField s')
    (by rw [CategoryTheory.CommSq.fiberBaseChangeMap_def];
        exact isPullback_fiberToSpecResidueField_of_isPullback H s')
    ((Scheme.Modules.pullback (f.fiberι (g s'))).obj M) n).trans
      (cohomologyBaseLinearEquivOfIso (S'.residueField s')
        (CategoryTheory.CommSq.fiberBaseChangeCoefficientIso H.toCommSq M s') n)

/-- The fibre cohomology comparison sends a pure tensor to the scalar multiple of pullback,
transported through the canonical identification of the two coefficient pullbacks. -/
@[simp]
lemma fiberCohomologyBaseChangeLinearEquiv_tmul (H : IsPullback g' f' f g)
    (M : X.Modules) (n : ℕ) (s' : S')
    [CompactSpace (f.fiber (g s'))] [QuasiSeparatedSpace (f.fiber (g s'))]
    [((Scheme.Modules.pullback (f.fiberι (g s'))).obj M).IsQuasicoherent] :
    letI := f.fiberOverSpecResidueField (g s')
    letI := f'.fiberOverSpecResidueField s'
    letI : Algebra (S.residueField (g s')) (S'.residueField s') :=
      (g.residueFieldMap s').hom.toAlgebra
    ∀ (r' : S'.residueField s')
      (x : Cohomology ((Scheme.Modules.pullback (f.fiberι (g s'))).obj M) n),
      fiberCohomologyBaseChangeLinearEquiv H M n s' (r' ⊗ₜ x) =
        r' • cohomologyMapBaseLinear (S'.residueField s') (f'.fiber s')
          (CategoryTheory.CommSq.fiberBaseChangeCoefficientIso H.toCommSq M s').hom n
            ((CategoryTheory.CommSq.fiberBaseChangeMap H.toCommSq s').cohomologyPullback
              ((Scheme.Modules.pullback (f.fiberι (g s'))).obj M) n x) := by
  let := f.fiberOverSpecResidueField (g s')
  let := f'.fiberOverSpecResidueField s'
  let : Algebra (S.residueField (g s')) (S'.residueField s') :=
    (g.residueFieldMap s').hom.toAlgebra
  intro r' x
  simp only [fiberCohomologyBaseChangeLinearEquiv, LinearEquiv.trans_apply,
    cohomologyBaseChangeLinearEquiv_tmul, cohomologyBaseLinearEquivOfIso_apply]
  exact (cohomologyMapBaseLinear _ _ _ n).map_smul r' _

/-- Fibre cohomology finranks are invariant under arbitrary base change. When the two cohomology
modules are finite-dimensional, this is the corresponding equality of dimensions; otherwise
`Module.finrank` uses its zero convention. -/
theorem fiberCohomologyFinrank_baseChange (H : IsPullback g' f' f g)
    (M : X.Modules) (n : ℕ) (s' : S')
    [CompactSpace (f.fiber (g s'))] [QuasiSeparatedSpace (f.fiber (g s'))]
    [((Scheme.Modules.pullback (f.fiberι (g s'))).obj M).IsQuasicoherent] :
    fiberCohomologyFinrank ((Scheme.Modules.pullback g').obj M) f' n s' =
      fiberCohomologyFinrank M f n (g s') := by
  let := f.fiberOverSpecResidueField (g s')
  let := f'.fiberOverSpecResidueField s'
  let : Algebra (S.residueField (g s')) (S'.residueField s') :=
    (g.residueFieldMap s').hom.toAlgebra
  rw [AlgebraicGeometry.Scheme.Modules.fiberCohomologyFinrank_def,
    AlgebraicGeometry.Scheme.Modules.fiberCohomologyFinrank_def,
    ← (fiberCohomologyBaseChangeLinearEquiv H M n s').finrank_eq,
    Module.finrank_baseChange]

/-- Vanishing of fibre cohomology can be checked after any extension of the base point.
In particular, passing from a residue-field fibre to a geometric fibre detects vanishing. This
statement is independent of the finrank zero convention for infinite-dimensional modules. -/
theorem subsingleton_cohomology_fiber_baseChange_iff (H : IsPullback g' f' f g)
    (M : X.Modules) (n : ℕ) (s' : S')
    [CompactSpace (f.fiber (g s'))] [QuasiSeparatedSpace (f.fiber (g s'))]
    [((Scheme.Modules.pullback (f.fiberι (g s'))).obj M).IsQuasicoherent] :
    Subsingleton (Cohomology ((Scheme.Modules.pullback (f'.fiberι s')).obj
        ((Scheme.Modules.pullback g').obj M)) n) ↔
      Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι (g s'))).obj M) n) := by
  let := f.fiberOverSpecResidueField (g s')
  let := f'.fiberOverSpecResidueField s'
  let : Algebra (S.residueField (g s')) (S'.residueField s') :=
    (g.residueFieldMap s').hom.toAlgebra
  rw [← (fiberCohomologyBaseChangeLinearEquiv H M n s').toEquiv.subsingleton_congr]
  exact Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right _ _

end CategoryTheory.IsPullback

namespace AlgebraicGeometry.Scheme.Modules

section Field

variable {K : Type u} [Field K] {Y : Scheme.{u}} [Y.Over (Spec (.of K))] (N : Y.Modules)
  (s : Spec (.of K))

/-- Over the spectrum of a field `K`, the fibre of `Y ⟶ Spec K` at its point is the base change of
`Y` along the isomorphism `Spec κ(s) ≅ Spec K`, written as the spectrum of the ring map
`K ⟶ κ(s)`. -/
private lemma isPullback_fiberι_of_field :
    letI := (Y ↘ Spec (.of K)).fiberOverSpecResidueField s
    letI : Algebra K ((Spec (.of K)).residueField s) :=
      ((Scheme.ΓSpecIso (.of K)).inv ≫ (Spec (.of K)).presheaf.germ ⊤ s trivial ≫
        (Spec (.of K)).residue s).hom.toAlgebra
    IsPullback ((Y ↘ Spec (.of K)).fiberι s)
      ((Y ↘ Spec (.of K)).fiber s ↘ Spec (.of ((Spec (.of K)).residueField s)))
      (Y ↘ Spec (.of K))
      (Spec.map (CommRingCat.ofHom (algebraMap K ((Spec (.of K)).residueField s)))) := by
  -- The residue field map of the point is the composite of the residue field of `s` as a prime
  -- and the identification of the two residue fields.
  have key : ∀ g, (Spec (.of K)).fromSpecResidueField s = g →
      IsPullback ((Y ↘ Spec (.of K)).fiberι s) ((Y ↘ Spec (.of K)).fiberToSpecResidueField s)
        (Y ↘ Spec (.of K)) g := by
    rintro _ rfl
    exact IsPullback.of_hasPullback _ _
  refine key _ ?_
  rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField, ← Spec.map_comp,
    Scheme.Spec.algebraMap_residueFieldIso_inv]
  rfl

variable [CompactSpace Y] [QuasiSeparatedSpace Y] [N.IsQuasicoherent]

/-- **Fibre cohomology over a field.** For a quasi-compact quasi-separated scheme `Y` over a field
`K`, the fibre cohomology finrank of `Y ⟶ Spec K` at the point of `Spec K` is the dimension of
`Hⁿ(Y, N)` over `K`. -/
theorem fiberCohomologyFinrank_eq_finrank_cohomology (n : ℕ) :
    fiberCohomologyFinrank N (Y ↘ Spec (.of K)) n s = Module.finrank K (Cohomology N n) := by
  let := (Y ↘ Spec (.of K)).fiberOverSpecResidueField s
  let : Algebra K ((Spec (.of K)).residueField s) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ (Spec (.of K)).presheaf.germ ⊤ s trivial ≫
      (Spec (.of K)).residue s).hom.toAlgebra
  rw [fiberCohomologyFinrank_def]
  exact finrank_cohomology_pullback_eq_of_isPullback (isPullback_fiberι_of_field s) N n

/-- **Fibre cohomology over a field vanishes exactly when `Hⁿ(Y, N)` does.** For a
quasi-compact quasi-separated scheme `Y` over a field `K`, the cohomology of `N` on the fibre of
`Y ⟶ Spec K` at the point of `Spec K` vanishes if and only if `Hⁿ(Y, N)` vanishes. -/
theorem subsingleton_cohomology_fiber_iff_of_field (n : ℕ) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback ((Y ↘ Spec (.of K)).fiberι s)).obj N) n) ↔
      Subsingleton (Cohomology N n) := by
  let := (Y ↘ Spec (.of K)).fiberOverSpecResidueField s
  let : Algebra K ((Spec (.of K)).residueField s) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ (Spec (.of K)).presheaf.germ ⊤ s trivial ≫
      (Spec (.of K)).residue s).hom.toAlgebra
  exact subsingleton_cohomology_pullback_iff_of_isPullback (isPullback_fiberι_of_field s) N n

end Field

section Spec

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  [QuasiCompact (X ↘ Spec (.of R))] [QuasiSeparated (X ↘ Spec (.of R))]
  (M : X.Modules) [M.IsQuasicoherent] (p : PrimeSpectrum R)

/-- The base change of a quasi-compact quasi-separated scheme over `Spec R` to the residue field of
a prime is quasi-compact and quasi-separated. -/
private lemma compactSpace_quasiSeparatedSpace_pullback :
    CompactSpace ↥(Limits.pullback (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))) ∧
      QuasiSeparatedSpace ↥(Limits.pullback (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))) := by
  let ξ := Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))
  exact ⟨QuasiCompact.compactSpace_of_compactSpace (Limits.pullback.snd (X ↘ Spec (.of R)) ξ),
    quasiSeparatedSpace_of_quasiSeparated (Limits.pullback.snd (X ↘ Spec (.of R)) ξ)⟩

/-- **Fibre cohomology over a prime.** For a quasi-compact quasi-separated scheme `X` over
`Spec R` and a prime `p` of `R`, the fibre cohomology finrank of `X ⟶ Spec R` at `p` is the
dimension over `κ(p)` of the cohomology of the base change of `M` along `Spec κ(p) ⟶ Spec R`. -/
theorem fiberCohomologyFinrank_eq_finrank_cohomology_pullback (n : ℕ) :
    fiberCohomologyFinrank M (X ↘ Spec (.of R)) n p =
      Module.finrank p.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback (Limits.pullback.fst (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) n) := by
  let ξ := Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))
  obtain ⟨_, _⟩ := compactSpace_quasiSeparatedSpace_pullback (X := X) p
  have h := (IsPullback.of_hasPullback (X ↘ Spec (.of R)) ξ).fiberCohomologyFinrank_baseChange M n
    (IsLocalRing.closedPoint p.asIdeal.ResidueField)
  rw [Spec.map_algebraMap_residueField_closedPoint p] at h
  rw [← h]
  exact fiberCohomologyFinrank_eq_finrank_cohomology _ _ n

/-- **Fibre cohomology over a prime vanishes exactly when that of the concrete fibre does.** For
a quasi-compact quasi-separated scheme `X` over `Spec R` and a prime `p` of `R`, the cohomology of
`M` on the fibre of `X ⟶ Spec R` at `p` vanishes if and only if the cohomology of the base change
of `M` along `Spec κ(p) ⟶ Spec R` does. -/
theorem subsingleton_cohomology_fiber_iff_cohomology_pullback (n : ℕ) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback ((X ↘ Spec (.of R)).fiberι p)).obj M) n) ↔
      Subsingleton (Cohomology ((Scheme.Modules.pullback (Limits.pullback.fst (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) n) := by
  let ξ := Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))
  obtain ⟨_, _⟩ := compactSpace_quasiSeparatedSpace_pullback (X := X) p
  have h := IsPullback.subsingleton_cohomology_fiber_baseChange_iff
    (IsPullback.of_hasPullback (X ↘ Spec (.of R)) ξ) M n
    (IsLocalRing.closedPoint p.asIdeal.ResidueField)
  rw [Spec.map_algebraMap_residueField_closedPoint p] at h
  exact h.symm.trans (subsingleton_cohomology_fiber_iff_of_field (K := p.asIdeal.ResidueField)
    ((Scheme.Modules.pullback (Limits.pullback.fst (X ↘ Spec (.of R)) ξ)).obj M)
    (IsLocalRing.closedPoint p.asIdeal.ResidueField) n)

end Spec

end AlgebraicGeometry.Scheme.Modules
