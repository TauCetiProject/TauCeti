/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Fiber
public import TauCeti.AlgebraicGeometry.Restrict
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Fibers.BaseChange
import TauCeti.AlgebraicGeometry.Fibers.ResidueField

/-!
# Cohomology of fibres under arbitrary base change

The residue-field fibre of a base-changed family is the extension of the original fibre
along the induced map of residue fields. Thus its quasi-coherent cohomology is the scalar
extension of the original fibre cohomology, in every degree. The base change of the family
need not be flat. Quasi-compactness and quasi-separatedness suffice for the family.

The comparison uses the existing scheme-module cohomology and its canonical residue-field
actions. It does not assert the higher-direct-image sheaf base-change theorem.

At any field-valued point, the cohomology of the pullback has the same finrank as the fibre
cohomology at its image. In particular, over `Spec R` the fibre at a prime `p` has the same
finrank as the cohomology of the pullback along `Spec κ(p) ⟶ Spec R`. This is the form used
by the affine semicontinuity theorems.

`Scheme.Hom.subsingleton_cohomology_fiber_iff_subsingleton_cohomology_pullback_residueField`
compares cohomology vanishing on the fibre over `hU.fromSpec p` with vanishing on the pullback
of `f⁻¹ U ⟶ Spec Γ(S, U)` along `Spec κ(p)`. The chart vanishing predicate
`Scheme.Hom.SubsingletonCohomologyAtChartClosedPoints` expresses vanishing over the maximal
ideals of the chart ring; its characteristic equivalence identifies this condition with
vanishing over every point closed in the affine open.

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
    (H.isPullback_fiberBaseChangeMap s')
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
  rw [fiberCohomologyBaseChangeLinearEquiv, LinearEquiv.trans_apply,
    cohomologyBaseChangeLinearEquiv_tmul (H.isPullback_fiberBaseChangeMap s'),
    cohomologyBaseLinearEquivOfIso_apply]
  exact (cohomologyMapBaseLinear (S'.residueField s') (f'.fiber s')
    (H.toCommSq.fiberBaseChangeCoefficientIso M s').hom n).map_smul r' _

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

/-- Vanishing of fibre cohomology is independent of the chosen pullback presentation of
the scheme-theoretic fibre along the residue-field point. -/
theorem subsingleton_cohomology_fiber_iff {s : S}
    {p : X' ⟶ X} {q : X' ⟶ Spec (S.residueField s)}
    (H : IsPullback p q f (S.fromSpecResidueField s)) (M : X.Modules) (n : ℕ) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj M) n) ↔
      Subsingleton (Cohomology ((Scheme.Modules.pullback p).obj M) n) := by
  let e : X' ≅ f.fiber s :=
    H.isoIsPullback _ _ (IsPullback.of_hasPullback f (S.fromSpecResidueField s))
  let : (f.fiber s).Over (Spec (S.residueField s)) := f.fiberOverSpecResidueField s
  let : X'.Over (Spec (S.residueField s)) := ⟨e.hom ≫ f.fiberToSpecResidueField s⟩
  let : e.hom.IsOver (Spec (S.residueField s)) := ⟨rfl⟩
  let A := (Scheme.Modules.pullback (f.fiberι s)).obj M
  let eA := e.hom.cohomologyPullbackBaseLinearEquivOfIsIso (S.residueField s) A n
  exact eA.toEquiv.subsingleton_congr.symm.trans <|
    subsingleton_cohomology_congr ((pullbackComp _ _).app M ≪≫
      (pullbackCongr (H.isoIsPullback_hom_fst _ _ _)).app M) n

end CategoryTheory.IsPullback

namespace AlgebraicGeometry.Scheme.Modules

section Field

variable {K : Type u} [Field K] {Y : Scheme.{u}} [Y.Over (Spec (.of K))] (N : Y.Modules)
  (s : Spec (.of K))

/-- **Fibre cohomology over a field.** For a quasi-compact quasi-separated scheme `Y` over a field
`K`, the fibre cohomology finrank of `Y ⟶ Spec K` at the point of `Spec K` is the dimension of
`Hⁿ(Y, N)` over `K`. -/
theorem fiberCohomologyFinrank_eq_finrank_cohomology [CompactSpace Y] [QuasiSeparatedSpace Y]
    [N.IsQuasicoherent] (n : ℕ) :
    fiberCohomologyFinrank N (Y ↘ Spec (.of K)) n s = Module.finrank K (Cohomology N n) := by
  let := (Y ↘ Spec (.of K)).fiberOverSpecResidueField s
  obtain ⟨_, -, he⟩ := Spec.exists_algebra_residueField s
  rw [fiberCohomologyFinrank_def]
  exact finrank_cohomology_pullback_eq_of_isPullback
    (Scheme.Hom.isPullback_fiberι_over_spec s he) N n

/-- **Fibre cohomology over a field vanishes exactly when `Hⁿ(Y, N)` does.** For a
scheme `Y` over a field `K`, the cohomology of `N` on the fibre of
`Y ⟶ Spec K` at the point of `Spec K` vanishes if and only if `Hⁿ(Y, N)` vanishes. -/
theorem subsingleton_cohomology_fiber_iff_of_field (n : ℕ) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback ((Y ↘ Spec (.of K)).fiberι s)).obj N) n) ↔
      Subsingleton (Cohomology N n) := by
  let g := (Spec (.of K)).fromSpecResidueField s
  have H : IsPullback (𝟙 Y) ((Y ↘ Spec (.of K)) ≫ inv g) (Y ↘ Spec (.of K)) g :=
    IsPullback.of_horiz_isIso ⟨by simp [g]⟩
  exact (H.subsingleton_cohomology_fiber_iff N n).trans
    (subsingleton_cohomology_congr ((pullbackId Y).app N) n)

end Field

end AlgebraicGeometry.Scheme.Modules

namespace CategoryTheory.IsPullback

/-- **Fibre cohomology at a field-valued point.** Let `t : Spec k ⟶ S` be a point of `S` with values
in a field, with image `s`, such that the fibre `X_s` of `π : X ⟶ S` is quasi-compact and
quasi-separated, and let `Y = X ×_S Spec k`. If the pullback `M_s` of `M` to `X_s` is
quasi-coherent, then the cohomology in degree `n` of the pullback of `M` to `Y`, over `k`, and
`Hⁿ(X_s, M_s)`, over `κ(s)`, have the same finrank. This is an equality of dimensions when they are
finite-dimensional. -/
theorem finrank_cohomology_pullback_eq_fiberCohomologyFinrank
    {π : X ⟶ S} {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    {g : Y ⟶ X} {t : Spec (.of k) ⟶ S}
    (H : IsPullback g (Y ↘ Spec (.of k)) π t) (M : X.Modules) (n : ℕ) (x : Spec (.of k))
    [CompactSpace (π.fiber (t x))] [QuasiSeparatedSpace (π.fiber (t x))]
    [((Scheme.Modules.pullback (π.fiberι (t x))).obj M).IsQuasicoherent] :
    Module.finrank k (Cohomology ((Scheme.Modules.pullback g).obj M) n) =
      fiberCohomologyFinrank M π n (t x) := by
  obtain rfl : x = IsLocalRing.closedPoint k := Subsingleton.elim _ _
  -- `Y` is the base change of the fibre along the extension of `κ(s)` given by `t`.
  obtain ⟨l, rfl, hl⟩ := H.exists_isPullback_fiberToSpecResidueField
  let := π.fiberOverSpecResidueField (t (IsLocalRing.closedPoint k))
  let K : Type u := S.residueField (t (IsLocalRing.closedPoint k))
  let : Algebra K k := (S.descResidueField (Scheme.stalkClosedPointTo t)).hom.toAlgebra
  have e : CommRingCat.ofHom (algebraMap K k) =
      S.descResidueField (Scheme.stalkClosedPointTo t) := by
    rw [RingHom.algebraMap_toAlgebra]
    exact CommRingCat.ofHom_hom _
  rw [← e] at hl
  rw [fiberCohomologyFinrank_def,
    ← finrank_cohomology_congr k ((pullbackComp l (π.fiberι _)).app M) n]
  exact finrank_cohomology_pullback_eq_of_isPullback hl _ n

/-- **Fibre cohomology at a field-valued point.** Let `Y` be the base change of a quasi-compact
quasi-separated morphism `π` along `t : Spec k ⟶ S`, for a field `k`. For a quasi-coherent sheaf `M`
on `X`, the cohomology of `M` vanishes on the fibre of `π` over the image of `t` if and only if the
cohomology of the pullback of `M` to `Y` vanishes. -/
theorem subsingleton_cohomology_fiber_iff_of_field
    {π : X ⟶ S} [QuasiCompact π] [QuasiSeparated π]
    {k : Type u} [Field k] {Y : Scheme.{u}} {g : Y ⟶ X} {q : Y ⟶ Spec (.of k)}
    {t : Spec (.of k) ⟶ S} (H : IsPullback g q π t) (M : X.Modules) [M.IsQuasicoherent]
    (n : ℕ) (x : Spec (.of k)) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback (π.fiberι (t x))).obj M) n) ↔
      Subsingleton (Cohomology ((Scheme.Modules.pullback g).obj M) n) := by
  let : Y.Over (Spec (.of k)) := ⟨q⟩
  exact (H.subsingleton_cohomology_fiber_baseChange_iff M n x).symm.trans
    (Scheme.Modules.subsingleton_cohomology_fiber_iff_of_field (K := k) _ x n)

end CategoryTheory.IsPullback

namespace AlgebraicGeometry.Scheme.Modules

section Spec

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  [QuasiCompact (X ↘ Spec (.of R))] [QuasiSeparated (X ↘ Spec (.of R))]
  (M : X.Modules) [M.IsQuasicoherent] (p : PrimeSpectrum R)

/-- **Fibre cohomology over a prime.** For a quasi-compact quasi-separated scheme `X` over
`Spec R` and a prime `p` of `R`, the fibre cohomology finrank of `X ⟶ Spec R` at `p` is the
dimension over `κ(p)` of the cohomology of the base change of `M` along `Spec κ(p) ⟶ Spec R`. -/
theorem fiberCohomologyFinrank_eq_finrank_cohomology_pullback (n : ℕ) :
    fiberCohomologyFinrank M (X ↘ Spec (.of R)) n p =
      Module.finrank p.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback (Limits.pullback.fst (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) n) := by
  let ξ := Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))
  let K := p.asIdeal.ResidueField
  let Y := Limits.pullback (X ↘ Spec (.of R)) ξ
  have H : IsPullback (Limits.pullback.fst _ _) (Y ↘ Spec (.of K)) (X ↘ Spec (.of R)) ξ :=
    .of_hasPullback _ _
  have h := H.finrank_cohomology_pullback_eq_fiberCohomologyFinrank (k := K) (Y := Y) M n
    (IsLocalRing.closedPoint K)
  rw [Spec.map_algebraMap_residueField_closedPoint p] at h
  exact h.symm

omit [QuasiCompact (X ↘ Spec (.of R))] [QuasiSeparated (X ↘ Spec (.of R))]
  [M.IsQuasicoherent] in
/-- **Fibre cohomology over a prime vanishes exactly when that of the concrete fibre does.** For
a scheme `X` over `Spec R` and a prime `p` of `R`, the cohomology of
`M` on the fibre of `X ⟶ Spec R` at `p` vanishes if and only if the cohomology of the base change
of `M` along `Spec κ(p) ⟶ Spec R` does. -/
theorem subsingleton_cohomology_fiber_iff_cohomology_pullback (n : ℕ) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback ((X ↘ Spec (.of R)).fiberι p)).obj M) n) ↔
      Subsingleton (Cohomology ((Scheme.Modules.pullback (Limits.pullback.fst (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) n) := by
  let ξ := Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))
  let e := Scheme.Spec.mapIso (Scheme.Spec.residueFieldIso (.of R) p).symm.op
  have H := (IsPullback.of_hasPullback (X ↘ Spec (.of R)) ξ).of_iso
    (Iso.refl _) (Iso.refl _) e.symm (Iso.refl _)
    (fst' := Limits.pullback.fst (X ↘ Spec (.of R)) ξ)
    (snd' := Limits.pullback.snd (X ↘ Spec (.of R)) ξ ≫ e.inv)
    (g' := (Spec (.of R)).fromSpecResidueField p)
    (f' := X ↘ Spec (.of R))
    (by simp) (by simp) (by simp) (by
      -- Unfold the inverse of the mapped residue-field isomorphism in the square's bottom edge.
      change ξ = e.inv ≫ (Spec (.of R)).fromSpecResidueField p
      calc
        ξ = e.inv ≫ (e.hom ≫ ξ) := by simp
        _ = _ := congrArg (e.inv ≫ ·)
          (Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (.of R) p))
  exact H.subsingleton_cohomology_fiber_iff M n

omit [QuasiCompact (X ↘ Spec (.of R))] [QuasiSeparated (X ↘ Spec (.of R))]
  [M.IsQuasicoherent] in
/-- If zeroth cohomology of `M` commutes with every base change `Spec A ⟶ Spec R`, and `M` has
nonzero zeroth cohomology on the residue fibre at `p`, then some global section of `M` is nonzero
on that fibre. -/
theorem exists_pullbackSections_fiberι_ne_zero_of_surjective_cohomologyBaseChange_zero
    (hp : 0 < fiberCohomologyFinrank M (X ↘ Spec (.of R)) 0 p)
    (h : ∀ {A : Type u} [CommRing A] [Algebra R A] {Y : Scheme.{u}} [Y.Over (Spec (.of A))]
      {j : Y ⟶ X} (H : IsPullback j (Y ↘ Spec (.of A)) (X ↘ Spec (.of R)) (Spec.algebraMap R A)),
      Function.Surjective (cohomologyBaseChange H.toCommSq M 0)) :
    ∃ s : Γ(M, ⊤), ((X ↘ Spec (.of R)).fiberι p).pullbackSections M ⊤ s ≠ 0 := by
  let y : Spec (.of R) := p
  let π := X ↘ Spec (.of R)
  let K := (Spec (.of R)).residueField y
  let _ := π.fiberOverSpecResidueField y
  let _ : Algebra R K := (Spec.preimage ((Spec (.of R)).fromSpecResidueField y)).hom.toAlgebra
  have hmap : Spec.algebraMap R K = (Spec (.of R)).fromSpecResidueField y :=
    Spec.map_preimage _
  have H : IsPullback (π.fiberι y) (π.fiber y ↘ Spec (.of K)) π (Spec.algebraMap R K) :=
    Scheme.Hom.isPullback_fiberι_over_spec y hmap
  have : Nontrivial (Cohomology ((Scheme.Modules.pullback (π.fiberι y)).obj M) 0) :=
    Module.nontrivial_of_finrank_pos ((fiberCohomologyFinrank_def M π 0 y) ▸ hp)
  exact exists_pullbackSections_ne_zero_of_surjective_cohomologyBaseChange_zero H.toCommSq M (h H)

end Spec

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

/-- Cohomology vanishes on a scheme-theoretic fibre exactly when it vanishes on the
pullback of the restriction over an affine open to the corresponding residue field. -/
theorem subsingleton_cohomology_fiber_iff_subsingleton_cohomology_pullback_residueField
    (f : X ⟶ S) (M : X.Modules) {U : S.Opens}
    (hU : IsAffineOpen U) (n : ℕ) (I : Ideal Γ(S, U)) [I.IsPrime] :
    let := f.preimageOverAffineOpen hU
    let a := Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) I.ResidueField))
    Subsingleton (Cohomology
      ((Scheme.Modules.pullback (f.fiberι (hU.fromSpec ⟨I, inferInstance⟩))).obj M) n) ↔
      Subsingleton (Cohomology ((Scheme.Modules.pullback
        (Limits.pullback.fst ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(S, U))) a)).obj
        ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj M)) n) := by
  intro _ a
  let p : PrimeSpectrum Γ(S, U) := ⟨I, inferInstance⟩
  rw [f.preimageOverAffineOpen_over hU]
  have H := f.isPullback_pullback_fst_comp_ι_fromSpecResidueField hU p
  exact (H.subsingleton_cohomology_fiber_iff M n).trans
    (subsingleton_cohomology_congr ((pullbackComp _ _).app M).symm n)

/-- Degree-`n` cohomology vanishes on the scheme-theoretic fibres over the closed
points of the affine open. -/
abbrev SubsingletonCohomologyAtChartClosedPoints (f : X ⟶ S) (M : X.Modules)
    {U : S.Opens} (hU : IsAffineOpen U)
    (n : ℕ) : Prop :=
  ∀ (I : Ideal Γ(S, U)) [I.IsMaximal],
    Subsingleton (Cohomology ((Scheme.Modules.pullback
      (f.fiberι (hU.fromSpec ⟨I, inferInstance⟩))).obj M) n)

/-- Vanishing of cohomology on the fibres over the closed points of an affine open passes to
isomorphic coefficients. -/
theorem SubsingletonCohomologyAtChartClosedPoints.of_iso {f : X ⟶ S} {M N : X.Modules}
    {U : S.Opens} {hU : IsAffineOpen U} {n : ℕ}
    (h : f.SubsingletonCohomologyAtChartClosedPoints M hU n) (e : M ≅ N) :
    f.SubsingletonCohomologyAtChartClosedPoints N hU n :=
  fun I _ ↦ (subsingleton_cohomology_congr ((Scheme.Modules.pullback _).mapIso e) n).mp (h I)

/-- The affine vanishing test is equivalent to vanishing over all points closed in the open. -/
theorem subsingletonCohomologyAtChartClosedPoints_iff (f : X ⟶ S) (M : X.Modules)
    {U : S.Opens} (hU : IsAffineOpen U)
    (n : ℕ) :
    f.SubsingletonCohomologyAtChartClosedPoints M hU n ↔
      ∀ x : U, IsClosed ({x} : Set U) →
        Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι x.val)).obj M) n) := by
  constructor
  · intro h x hx
    let p := hU.primeIdealOf x
    have : p.asIdeal.IsMaximal := (hU.isClosed_singleton_iff_primeIdealOf_isMaximal x).mp hx
    have he : hU.fromSpec ⟨p.asIdeal, inferInstance⟩ = x.val := hU.fromSpec_primeIdealOf x
    have hv := h p.asIdeal
    rw [he] at hv
    exact hv
  · intro h I hI
    let p : PrimeSpectrum Γ(S, U) := ⟨I, inferInstance⟩
    let x : U := ⟨hU.fromSpec p, hU.fromSpec_mem p⟩
    refine h x ((hU.isClosed_singleton_iff_primeIdealOf_isMaximal x).mpr ?_)
    simpa only [x, hU.primeIdealOf_fromSpec] using hI

end AlgebraicGeometry.Scheme.Hom
