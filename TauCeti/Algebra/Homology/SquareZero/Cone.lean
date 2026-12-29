/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SquareZero.Quotient
public import TauCeti.LinearAlgebra.LinearMap.Range
public import TauCeti.LinearAlgebra.Graded.Prod
public import TauCeti.LinearAlgebra.Graded.Shift
import TauCeti.Algebra.CharP.Two

/-!
# Mapping cones and cokernels of differential modules

The cone of an injective chain map `f : (M, d) → (N, e)` computes the homology of its cokernel
`N ⧸ range f` (`LinearMap.mappingConeQuotientHomologyEquiv`). The comparison projects a cone
cycle `(a, b)` to the class of `b` in the cokernel.
A homotopy `h` between two injective chain maps `f` and `g` gives the explicit shear
`(a, b) ↦ (a, b + h a)` between their cones (`LinearEquiv.skewProd`), and therefore an
equivalence between the homologies of their cokernels
(`LinearMap.quotientHomologyEquivOfHomotopy`). If `e c = f a`, it sends the class of `c` to the
class of `c - h a`.

When `M` and `N` carry zero differentials, the cone `(m, n) ↦ (0, f m)` of any linear map
`f : M → N`, injective or not, has homology `ker f × N ⧸ range f`
(`LinearMap.mappingConeZeroZeroHomologyEquiv`).

A chain map `f : (M, d) → (N, e)` and its mapping cone `C` fit into an exact triangle
`H(M) → H(N) → H(C) → H(M)`, of the maps induced by `f`, by the inclusion `n ↦ (0, n)` and by the
projection `(m, n) ↦ m`: exactness at `H(N)` holds over every ring
(`LinearMap.exact_homologyMap_homologyMap_inr`), and over a ring of characteristic two, where the
projection is a chain map (`LinearMap.fst_comp_mappingCone`), so does exactness at `H(C)` and at
`H(M)` (`LinearMap.exact_homologyMap_inr_homologyMap_fst`,
`LinearMap.exact_homologyMap_fst_homologyMap`). Over other rings the projection anticommutes with
the differentials.

For gradings `𝒜` of `M` and `ℬ` of `N`, if `d` and `e` have degree `q` and `f` has degree zero,
then the cone has degree `q` for the grading of `M × N` by the product of the shift of `𝒜` by `q`
and `ℬ` (`LinearMap.IsHomogeneous.mappingCone`): an element `m` of degree `p` of `M` sits in degree
`p - q` of the cone.

These constructions use the square-zero mapping cone `LinearMap.mappingCone`.
They apply to differential modules without requiring a grading or a splitting of
the quotient map. For example, they compare the complexes obtained by setting either of two
chain-homotopic polynomial variables to zero, when both variables act injectively.

`LinearMap.sub_eq_of_mappingCone_diagonal_homotopy` constructs the signed diagonal homotopy
between maps of two cones from the component identities. For chain maps this gives equality
on homology by `LinearMap.homologyMap_mappingCone_eq_of_diagonal_homotopy`.

## References

C. Weibel, *An Introduction to Homological Algebra*, Section 1.5 (mapping cones).
-/

public section

namespace LinearMap

section DiagonalGeneral

variable {S M N : Type*} [Semiring S] [AddCommGroup M] [Module S M]
  [AddCommMonoid N] [Module S N]
  (d : M →ₗ[S] M) (e : N →ₗ[S] N) (f : M →ₗ[S] N)

variable {M' N' : Type*} [AddCommGroup M'] [Module S M'] [AddCommGroup N'] [Module S N']
  (d' : M' →ₗ[S] M') (e' : N' →ₗ[S] N') (g : M' →ₗ[S] N')
  (F G : M × N →ₗ[S] M' × N') (u : M →ₗ[S] M') (v : N →ₗ[S] N')
  (h₁ : ∀ x, (F x).1 - (G x).1 = d' (u x.1) + u (d x.1))
  (h₂ : ∀ x, (F x).2 - (G x).2 = e' (v x.2) + v (e x.2) + (v (f x.1) - g (u x.1)))

include h₁ h₂

/-- Component homotopies with overlap correction `v ∘ₗ f - g ∘ₗ u` give a diagonal
homotopy between maps of cones. The shifted summand contributes the sign on `u`. -/
theorem sub_eq_of_mappingCone_diagonal_homotopy :
    F - G = mappingCone d' e' g ∘ₗ ((-u).prodMap v) +
      ((-u).prodMap v) ∘ₗ mappingCone d e f := by
  refine LinearMap.ext fun x ↦ ?_
  erw [LinearMap.sub_apply, LinearMap.add_apply]
  simp only [LinearMap.comp_apply, mappingCone_apply, prodMap_apply]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sub, h₁, Prod.fst_add]
    erw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, map_neg, neg_neg, neg_neg]
  · simp only [Prod.snd_sub, h₂, map_add, Prod.snd_add]
    erw [LinearMap.neg_apply, map_neg]
    abel

end DiagonalGeneral

variable {S M N : Type*} [Ring S] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
  (d : M →ₗ[S] M) (hd : d ∘ₗ d = 0) (e : N →ₗ[S] N) (he : e ∘ₗ e = 0)
  (f : M →ₗ[S] N) (hf : f ∘ₗ d = e ∘ₗ f)

section Diagonal

variable {M' N' : Type*} [AddCommGroup M'] [Module S M'] [AddCommGroup N'] [Module S N']
  (d' : M' →ₗ[S] M') (e' : N' →ₗ[S] N') (g : M' →ₗ[S] N')
  (F G : M × N →ₗ[S] M' × N') (u : M →ₗ[S] M') (v : N →ₗ[S] N')
  (h₁ : ∀ x, (F x).1 - (G x).1 = d' (u x.1) + u (d x.1))
  (h₂ : ∀ x, (F x).2 - (G x).2 = e' (v x.2) + v (e x.2) + (v (f x.1) - g (u x.1)))

include h₁ h₂

/-- Diagonally homotopic chain maps between two cones induce equal maps on homology. -/
theorem homologyMap_mappingCone_eq_of_diagonal_homotopy
    (hd' : d' ∘ₗ d' = 0) (he' : e' ∘ₗ e' = 0) (hg : g ∘ₗ d' = e' ∘ₗ g)
    (hF : F ∘ₗ mappingCone d e f = mappingCone d' e' g ∘ₗ F)
    (hG : G ∘ₗ mappingCone d e f = mappingCone d' e' g ∘ₗ G) :
    homologyMap F (mappingCone_comp_self f hd he hf) (mappingCone_comp_self g hd' he' hg) hF =
      homologyMap G (mappingCone_comp_self f hd he hf) (mappingCone_comp_self g hd' he' hg) hG :=
  homologyMap_eq_of_sub_eq F G ((-u).prodMap v) _ _ hF hG
    (sub_eq_of_mappingCone_diagonal_homotopy d e f d' e' g F G u v h₁ h₂)

end Diagonal

/-- The projection from the mapping cone to the cokernel sends `(a, b)` to the class of `b`. -/
def mappingConeQuotientProjection : M × N →ₗ[S] N ⧸ range f :=
  (range f).mkQ ∘ₗ snd S M N

/-- Evaluation of the mapping-cone projection. -/
@[simp]
theorem mappingConeQuotientProjection_apply (x : M × N) :
    mappingConeQuotientProjection f x = Submodule.Quotient.mk x.2 := (rfl)

/-- The cone projection commutes with the induced differential on the cokernel. -/
theorem mappingConeQuotientProjection_comp :
    mappingConeQuotientProjection f ∘ₗ mappingCone d e f =
      (range f).mapQ (range f) e (range_le_comap_range_of_comp_eq hf.symm) ∘ₗ
        mappingConeQuotientProjection f := by
  apply LinearMap.ext
  intro x
  simp only [comp_apply, mappingCone_apply, mappingConeQuotientProjection_apply,
    Submodule.mapQ_apply, Submodule.Quotient.mk_add]
  rw [(Submodule.Quotient.mk_eq_zero (range f)).mpr (mem_range_self _ x.1), zero_add]

variable {d e f} in
/-- The second coordinate of a cone cycle `(a, b)` is a cycle modulo `range f`:
`e b = f (-a)`. -/
theorem apply_snd_mem_range_of_mem_ker_mappingCone {x : M × N}
    (hx : x ∈ ker (mappingCone d e f)) : e x.2 ∈ range f := by
  have hz : f x.1 + e x.2 = 0 := by
    simpa only [mappingCone_apply, Prod.snd_zero] using congrArg Prod.snd (mem_ker.mp hx)
  exact ⟨-x.1, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_right hz).symm⟩

variable {d e f} in
include he hf in
/-- If `f` is an injective chain map and `e c = f a`, then `(-a, c)` is a cycle of the mapping
cone. -/
theorem mk_neg_mem_ker_mappingCone (hinj : Function.Injective f) {c : N} {a : M}
    (hc : e c = f a) : (-a, c) ∈ ker (mappingCone d e f) := by
  simp only [mem_ker, mappingCone_apply, map_neg, neg_neg,
    apply_eq_zero_of_apply_eq he hf hinj hc, hc, neg_add_cancel, Prod.mk_zero_zero]

/-- The cone of an injective chain map computes the homology of its cokernel. -/
theorem homologyMap_mappingConeQuotientProjection_bijective (hinj : Function.Injective f) :
    Function.Bijective (homologyMap (mappingConeQuotientProjection f)
      (mappingCone_comp_self f hd he hf)
      (e.mapQ_comp_mapQ_eq_zero he (range f) (range_le_comap_range_of_comp_eq hf.symm))
      (mappingConeQuotientProjection_comp d e f hf)) := by
  constructor
  · rw [homologyMap_injective_iff]
    rintro ⟨a, b⟩ hz hb
    have hz' : -d a = 0 ∧ f a + e b = 0 := by
      simpa only [mem_ker, mappingCone_apply, Prod.mk_eq_zero] using hz
    rw [mappingConeQuotientProjection_apply, Submodule.mk_mem_range_mapQ_iff] at hb
    obtain ⟨w, hw⟩ := hb
    obtain ⟨u, hu⟩ := mem_range.mp hw
    have ha : a = -d u := by
      apply hinj
      have hdu : e (f u) = f (d u) := (congr($hf u)).symm
      have hee : e (e w) = 0 := by simpa using congr($he w)
      have h := congrArg e hu
      simp only [map_sub, hee, sub_zero, hdu] at h
      rw [map_neg, h]
      exact eq_neg_of_add_eq_zero_left hz'.2
    refine ⟨(u, w), ?_⟩
    apply Prod.ext
    · simpa only [mappingCone_apply] using ha.symm
    · simpa only [mappingCone_apply] using (eq_sub_iff_add_eq.mp hu)
  · rw [homologyMap_surjective_iff]
    intro q hq
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective (range f) q
    obtain ⟨a, ha⟩ := (Submodule.mk_mem_ker_mapQ_iff b).mp hq
    refine ⟨(-a, b), mk_neg_mem_ker_mappingCone he hf hinj ha.symm, ?_⟩
    simp

/-- Homology of the mapping cone of an injective chain map is the homology of the
quotient by its range. The forward map is induced by projection onto the second coordinate. -/
noncomputable def mappingConeQuotientHomologyEquiv (hinj : Function.Injective f) :
    (mappingCone d e f).homology (mappingCone_comp_self f hd he hf) ≃ₗ[S]
      e.quotientHomology he (range f) (range_le_comap_range_of_comp_eq hf.symm) :=
  LinearEquiv.ofBijective _
    (homologyMap_mappingConeQuotientProjection_bijective d hd e he f hf hinj)

/-- The cone-to-quotient comparison on a representing cone cycle `(a, b)` is the class of `b`. -/
@[simp]
theorem mappingConeQuotientHomologyEquiv_mk (hinj : Function.Injective f)
    (z : ker (mappingCone d e f)) :
    mappingConeQuotientHomologyEquiv d hd e he f hf hinj (Submodule.Quotient.mk z) =
      quotientHomologyClass he (range_le_comap_range_of_comp_eq hf.symm) z.val.2
        (apply_snd_mem_range_of_mem_ker_mappingCone z.property) := by
  rw [mappingConeQuotientHomologyEquiv, LinearEquiv.ofBijective_apply, homologyMap_mk,
    quotientHomologyClass_def]
  simp only [mappingConeQuotientProjection_apply]

/-- The inverse cone-to-quotient comparison sends the class of `c`, where `e c = f a`, to the
class of the cone cycle `(-a, c)`. -/
theorem mappingConeQuotientHomologyEquiv_symm_quotientHomologyClass
    (hinj : Function.Injective f) (c : N) (a : M) (hc : e c = f a) :
    (mappingConeQuotientHomologyEquiv d hd e he f hf hinj).symm
        (quotientHomologyClass he (range_le_comap_range_of_comp_eq hf.symm) c
          (mem_range.mpr ⟨a, hc.symm⟩)) =
      Submodule.Quotient.mk ⟨(-a, c), mk_neg_mem_ker_mappingCone he hf hinj hc⟩ := by
  rw [LinearEquiv.symm_apply_eq, mappingConeQuotientHomologyEquiv_mk]

variable (g h : M →ₗ[S] N) (hg : g ∘ₗ d = e ∘ₗ g)
  (hh : f - g = e ∘ₗ h + h ∘ₗ d)

include hh in
/-- The shear `(a, b) ↦ (a, b + h a)` intertwines the cone differentials of homotopic chain
maps. -/
theorem skewProd_comp_mappingCone :
    ((LinearEquiv.refl S M).skewProd (LinearEquiv.refl S N) h).toLinearMap ∘ₗ mappingCone d e f =
      mappingCone d e g ∘ₗ ((LinearEquiv.refl S M).skewProd (LinearEquiv.refl S N) h).toLinearMap
    := by
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · simp only [comp_apply, LinearEquiv.coe_toLinearMap, mappingCone_apply,
      LinearEquiv.skewProd_apply,
      LinearEquiv.refl_apply]
  · have hx : f x.1 - g x.1 = e (h x.1) + h (d x.1) := congr($hh x.1)
    simp only [comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.skewProd_apply,
      LinearEquiv.refl_apply, mappingCone_apply, map_add, map_neg]
    have hfx : f x.1 = g x.1 + e (h x.1) + h (d x.1) := by
      rw [sub_eq_iff_eq_add] at hx
      rw [hx]
      abel
    rw [hfx]
    abel

include he hf hh in
/-- If `f` is injective, `f` and `g` are homotopic through `h`, and `e c = f a`, then
`e (c - h a) = g a`. -/
theorem apply_sub_eq_of_homotopy (hinj : Function.Injective f) {c : N} {a : M}
    (hc : e c = f a) : e (c - h a) = g a := by
  have hx : f a - g a = e (h a) + h (d a) := congr($hh a)
  rw [apply_eq_zero_of_apply_eq he hf hinj hc, map_zero, add_zero] at hx
  rw [map_sub, hc, ← hx, sub_sub_cancel]

omit hd

/-- Homotopic injective chain maps have isomorphic cokernel homologies.
The comparison factors through their mapping cones and uses the specified homotopy `h`. -/
noncomputable def quotientHomologyEquivOfHomotopy
    (hfi : Function.Injective f) (hgi : Function.Injective g) :
    e.quotientHomology he (range f) (range_le_comap_range_of_comp_eq hf.symm) ≃ₗ[S]
      e.quotientHomology he (range g) (range_le_comap_range_of_comp_eq hg.symm) := by
  have hd : d ∘ₗ d = 0 := LinearMap.ext fun x =>
    apply_eq_zero_of_apply_eq he hf hfi (c := f x) (congr($hf x)).symm
  exact (mappingConeQuotientHomologyEquiv d hd e he f hf hfi).symm.trans
    ((((LinearEquiv.refl S M).skewProd (LinearEquiv.refl S N) h).homologyEquiv
      (mappingCone_comp_self f hd he hf) (mappingCone_comp_self g hd he hg)
      (skewProd_comp_mappingCone d e f g h hh)).trans
        (mappingConeQuotientHomologyEquiv d hd e he g hg hgi))

/-- If `e c = f a`, the homotopy comparison sends the class of `c` modulo `range f` to the class
of `c - h a` modulo `range g`. -/
theorem quotientHomologyEquivOfHomotopy_quotientHomologyClass
    (hfi : Function.Injective f) (hgi : Function.Injective g) (c : N) (a : M) (hc : e c = f a) :
    quotientHomologyEquivOfHomotopy d e he f hf g h hg hh hfi hgi
        (quotientHomologyClass he (range_le_comap_range_of_comp_eq hf.symm) c
          (mem_range.mpr ⟨a, hc.symm⟩)) =
      quotientHomologyClass he (range_le_comap_range_of_comp_eq hg.symm) (c - h a)
        (mem_range.mpr ⟨a, (apply_sub_eq_of_homotopy d e he f hf g h hh hfi hc).symm⟩) := by
  have hd : d ∘ₗ d = 0 := LinearMap.ext fun x =>
    apply_eq_zero_of_apply_eq he hf hfi (c := f x) (congr($hf x)).symm
  rw [quotientHomologyEquivOfHomotopy, LinearEquiv.trans_apply,
    mappingConeQuotientHomologyEquiv_symm_quotientHomologyClass d hd e he f hf hfi c a hc,
    LinearEquiv.trans_apply,
    LinearEquiv.homologyEquiv_mk, mappingConeQuotientHomologyEquiv_mk]
  congr 1
  simp [sub_eq_add_neg]

/-- The inverse homotopy comparison is the comparison along the reversed homotopy `-h`. -/
@[simp]
theorem quotientHomologyEquivOfHomotopy_symm
    (hfi : Function.Injective f) (hgi : Function.Injective g) :
    (quotientHomologyEquivOfHomotopy d e he f hf g h hg hh hfi hgi).symm =
      quotientHomologyEquivOfHomotopy d e he g hg f (-h) hf
        (by rw [comp_neg, neg_comp, ← neg_add, ← hh, neg_sub]) hgi hfi := by
  ext x
  rw [LinearEquiv.symm_apply_eq]
  obtain ⟨c, hc, rfl⟩ := exists_quotientHomologyClass_eq he x
  obtain ⟨a, ha⟩ := mem_range.mp hc
  rw [quotientHomologyEquivOfHomotopy_quotientHomologyClass (hc := ha.symm),
    quotientHomologyEquivOfHomotopy_quotientHomologyClass (hc := ?_)]
  · congr 1
    rw [LinearMap.neg_apply, sub_neg_eq_add, add_sub_cancel_right]
  · have hx : f a - g a = e (h a) + h (d a) := congr($hh a)
    rw [apply_eq_zero_of_apply_eq he hg hgi ha.symm, map_zero, add_zero] at hx
    rw [LinearMap.neg_apply, sub_neg_eq_add, map_add, ← ha, ← hx, add_sub_cancel]

section ZeroDifferential

/-! ### Cones of maps between modules with zero differential -/

variable {S M N : Type*} [Ring S] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
  {f : M →ₗ[S] N}

variable (f) in
/-- The mapping cone `(m, n) ↦ (0, f m)` of a linear map between modules with zero differentials
squares to zero. -/
theorem mappingCone_zero_zero_comp_self :
    mappingCone (0 : M →ₗ[S] M) (0 : N →ₗ[S] N) f ∘ₗ mappingCone 0 0 f = 0 :=
  mappingCone_comp_self f (zero_comp 0) (zero_comp 0) (by rw [comp_zero, zero_comp])

/-- The cycles `(m, n)` of the cone of `f` between modules with zero differentials are those with
`f m = 0`. -/
theorem mem_ker_mappingCone_zero_zero_iff {x : M × N} :
    x ∈ ker (mappingCone (0 : M →ₗ[S] M) (0 : N →ₗ[S] N) f) ↔ x.1 ∈ ker f := by
  simp [Prod.ext_iff]

/-- The boundaries of the cone of `f` between modules with zero differentials are the pairs
`(0, f m)`. -/
theorem mem_range_mappingCone_zero_zero_iff {x : M × N} :
    x ∈ range (mappingCone (0 : M →ₗ[S] M) (0 : N →ₗ[S] N) f) ↔ x.1 = 0 ∧ x.2 ∈ range f := by
  constructor
  · rintro ⟨y, rfl⟩
    simp
  · rintro ⟨h₁, m, h₂⟩
    exact ⟨(m, 0), Prod.ext (by simp [h₁]) (by simp [h₂])⟩

variable (f) in
/-- A cycle `(m, n)` of the cone of `f` between modules with zero differentials, sent to `m` in the
kernel of `f` and to the class of `n` in the cokernel of `f`. -/
private def mappingConeZeroZeroCyclesMap :
    ker (mappingCone (0 : M →ₗ[S] M) (0 : N →ₗ[S] N) f) →ₗ[S] ker f × (N ⧸ range f) :=
  ((fst S M N ∘ₗ (ker _).subtype).codRestrict (ker f)
    fun z ↦ mem_ker_mappingCone_zero_zero_iff.mp z.property).prod
    ((range f).mkQ ∘ₗ snd S M N ∘ₗ (ker _).subtype)

private theorem mappingConeZeroZeroCyclesMap_apply
    (z : ker (mappingCone (0 : M →ₗ[S] M) (0 : N →ₗ[S] N) f)) :
    mappingConeZeroZeroCyclesMap f z =
      (⟨(z : M × N).1, mem_ker_mappingCone_zero_zero_iff.mp z.property⟩,
        Submodule.Quotient.mk (z : M × N).2) :=
  (rfl)

private theorem ker_mappingConeZeroZeroCyclesMap :
    ker (mappingConeZeroZeroCyclesMap f) =
      (mappingCone (0 : M →ₗ[S] M) (0 : N →ₗ[S] N) f).boundariesInKer := by
  ext z
  rw [mem_boundariesInKer, mem_range_mappingCone_zero_zero_iff, mem_ker,
    mappingConeZeroZeroCyclesMap_apply, Prod.mk_eq_zero, Submodule.mk_eq_zero,
    Submodule.Quotient.mk_eq_zero]

private theorem mappingConeZeroZeroCyclesMap_surjective :
    Function.Surjective (mappingConeZeroZeroCyclesMap f) := by
  rintro ⟨m, n⟩
  obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ n
  exact ⟨⟨(m, n), mem_ker_mappingCone_zero_zero_iff.mpr m.property⟩, by
    simp [mappingConeZeroZeroCyclesMap_apply]⟩

variable (f) in
/-- **Homology of the cone of a map between modules with zero differentials.** The cone
`(m, n) ↦ (0, f m)` of `f : M → N` has homology `ker f × coker f`: the class of a cycle `(m, n)`
goes to `m` and to the class of `n`. -/
noncomputable def mappingConeZeroZeroHomologyEquiv :
    (mappingCone (0 : M →ₗ[S] M) (0 : N →ₗ[S] N) f).homology
        (mappingCone_zero_zero_comp_self f) ≃ₗ[S]
      ker f × (N ⧸ range f) :=
  Submodule.quotEquivOfEq _ _ ker_mappingConeZeroZeroCyclesMap.symm ≪≫ₗ
    (mappingConeZeroZeroCyclesMap f).quotKerEquivOfSurjective
      mappingConeZeroZeroCyclesMap_surjective

/-- The class of a cycle `(m, n)` of the cone of `f` goes to `m` and to the class of `n`. -/
@[simp]
theorem mappingConeZeroZeroHomologyEquiv_mk
    (z : ker (mappingCone (0 : M →ₗ[S] M) (0 : N →ₗ[S] N) f)) :
    mappingConeZeroZeroHomologyEquiv f (Submodule.Quotient.mk z) =
      (⟨(z : M × N).1, mem_ker_mappingCone_zero_zero_iff.mp z.property⟩,
        Submodule.Quotient.mk (z : M × N).2) := by
  rw [mappingConeZeroZeroHomologyEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    quotKerEquivOfSurjective_apply_mk, mappingConeZeroZeroCyclesMap_apply]

/-- The inverse of the homology of the cone of `f` sends `m` in the kernel of `f` and the class of
`n` to the class of the cycle `(m, n)`. -/
@[simp]
theorem mappingConeZeroZeroHomologyEquiv_symm_mk (m : ker f) (n : N) :
    (mappingConeZeroZeroHomologyEquiv f).symm (m, Submodule.Quotient.mk n) =
      Submodule.Quotient.mk ⟨((m : M), n), mem_ker_mappingCone_zero_zero_iff.mpr m.property⟩ := by
  rw [LinearEquiv.symm_apply_eq, mappingConeZeroZeroHomologyEquiv_mk]

end ZeroDifferential

section ExactTriangle

/-! ### The exact triangle of a mapping cone -/

variable {S M N : Type*} [Ring S] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
  {d : M →ₗ[S] M} {e : N →ₗ[S] N}

variable (d) in
/-- The inclusion `n ↦ (0, n)` of `N` into the mapping cone of `f` is a chain map. -/
theorem inr_comp_eq_mappingCone_comp_inr (f : M →ₗ[S] N) :
    inr S M N ∘ₗ e = mappingCone d e f ∘ₗ inr S M N := by
  ext n <;> simp

variable (e) in
/-- Over a ring of characteristic two, the projection `(m, n) ↦ m` from the mapping cone of `f` to
`M` is a chain map: the cone sends `(m, n)` to `(-d m, f m + e n)`, and `-d m = d m`. -/
theorem fst_comp_mappingCone [CharP S 2] (f : M →ₗ[S] N) :
    fst S M N ∘ₗ mappingCone d e f = d ∘ₗ fst S M N := by
  refine LinearMap.ext fun x => ?_
  rw [comp_apply, mappingCone_apply, fst_apply, comp_apply, fst_apply,
    TauCeti.neg_eq_self_of_charTwo S]

variable (f : M →ₗ[S] N) (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0) (hf : f ∘ₗ d = e ∘ₗ f)

/-- **Exactness of the triangle of a mapping cone at `N`.** A class of `N` dies in the homology of
the mapping cone of `f` exactly when it is the image of a class of `M`: if `(0, n)` is the boundary
of `(a, b)`, then `a` is a cycle and `n = f a + e b`. -/
theorem exact_homologyMap_homologyMap_inr :
    Function.Exact (homologyMap f hd he hf)
      (homologyMap (inr S M N) he (mappingCone_comp_self f hd he hf)
        (inr_comp_eq_mappingCone_comp_inr d f)) := by
  intro c
  obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [homologyMap_mk, Submodule.Quotient.mk_eq_zero, mem_boundariesInKer]
  constructor
  · rintro ⟨⟨a, b⟩, hab⟩
    simp only [mappingCone_apply, coe_inr, Prod.mk.injEq, neg_eq_zero] at hab
    refine ⟨Submodule.Quotient.mk ⟨a, hab.1⟩, ?_⟩
    rw [homologyMap_mk, Submodule.Quotient.eq, mem_boundariesInKer]
    exact ⟨-b, by simp [← hab.2]⟩
  · rintro ⟨c, hc⟩
    obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rw [homologyMap_mk, Submodule.Quotient.eq, mem_boundariesInKer] at hc
    obtain ⟨b, hb⟩ := hc
    refine ⟨(a, -b), Prod.ext (by simp [mem_ker.mp ha]) ?_⟩
    simp only [mappingCone_apply, map_neg, coe_inr]
    rw [hb]
    simp

/-- **Exactness of the triangle of a mapping cone at the cone**, over a ring of characteristic
two. A class of the cone has vanishing first component in the homology of `M` exactly when it comes
from a class of `N`: if `(m, n)` is a cycle with `m = d a`, then `(m, n)` differs from the cycle
`(0, n + f a)` by the boundary of `(a, 0)`. -/
theorem exact_homologyMap_inr_homologyMap_fst [CharP S 2] :
    Function.Exact
      (homologyMap (inr S M N) he (mappingCone_comp_self f hd he hf)
        (inr_comp_eq_mappingCone_comp_inr d f))
      (homologyMap (fst S M N) (mappingCone_comp_self f hd he hf) hd
        (fst_comp_mappingCone e f)) := by
  intro c
  obtain ⟨⟨⟨m, n⟩, hmn⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have hmn' := hmn
  simp only [mem_ker, mappingCone_apply, Prod.mk_eq_zero, neg_eq_zero] at hmn'
  rw [homologyMap_mk, Submodule.Quotient.mk_eq_zero, mem_boundariesInKer]
  constructor
  · rintro ⟨a, ha⟩
    have ha' : d a = m := by simpa using ha
    have hn : n + f a ∈ ker e := by
      rw [mem_ker, map_add, ← comp_apply e f, ← hf, comp_apply, ha', add_comm]
      exact hmn'.2
    refine ⟨Submodule.Quotient.mk ⟨n + f a, hn⟩, ?_⟩
    rw [homologyMap_mk, Submodule.Quotient.eq, mem_boundariesInKer]
    refine ⟨(a, 0), Prod.ext ?_ ?_⟩
    · simp [ha', TauCeti.neg_eq_self_of_charTwo S]
    · simp
  · rintro ⟨c, hc⟩
    obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rw [homologyMap_mk, Submodule.Quotient.eq, mem_boundariesInKer] at hc
    obtain ⟨⟨a₁, a₂⟩, ha⟩ := hc
    exact ⟨a₁, by simpa [TauCeti.neg_eq_self_of_charTwo S] using congr($ha.1)⟩

/-- **Exactness of the triangle of a mapping cone at `M`**, over a ring of characteristic two. A
class of `M` is sent to zero in the homology of `N` exactly when it is the first component of a
class of the cone: if `m` is a cycle with `f m = e c`, then `(m, -c)` is a cycle of the cone. -/
theorem exact_homologyMap_fst_homologyMap [CharP S 2] :
    Function.Exact
      (homologyMap (fst S M N) (mappingCone_comp_self f hd he hf) hd (fst_comp_mappingCone e f))
      (homologyMap f hd he hf) := by
  intro c
  obtain ⟨⟨m, hm⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [homologyMap_mk, Submodule.Quotient.mk_eq_zero, mem_boundariesInKer]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨Submodule.Quotient.mk ⟨(m, -c), ?_⟩, ?_⟩
    · simp [mem_ker.mp hm, hc]
    · rw [homologyMap_mk]
      exact congrArg _ (Subtype.ext (fst_apply _ _ _ _))
  · rintro ⟨c, hc⟩
    obtain ⟨⟨⟨a, b⟩, hab⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rw [homologyMap_mk, Submodule.Quotient.eq, mem_boundariesInKer] at hc
    obtain ⟨u, hu⟩ := hc
    simp only [mem_ker, mappingCone_apply, Prod.mk_eq_zero, neg_eq_zero] at hab
    have hu' : d u = a - m := by simpa using hu
    refine ⟨-b - f u, ?_⟩
    rw [map_sub, map_neg, ← comp_apply e f, ← hf, comp_apply, hu', map_sub,
      eq_neg_of_add_eq_zero_left hab.2]
    abel

end ExactTriangle

section Grading

open TauCeti

variable {S M N ι : Type*} [Ring S] [AddCommGroup M] [Module S M] [AddCommMonoid N]
  [Module S N] [AddZeroClass ι] {d : M →ₗ[S] M} {e : N →ₗ[S] N} {f : M →ₗ[S] N}
  {𝒜 : ι → Submodule S M} {ℬ : ι → Submodule S N} {q : ι}

/-- **The grading of a mapping cone.** If `d` and `e` have degree `q` and `f` has degree zero,
the mapping cone `(m, n) ↦ (-d m, f m + e n)` has degree `q` for the grading of `M × N` by the
product of the shift of `𝒜` by `q` and `ℬ`, in which an element of degree `p` of `M` has degree
`p - q`. -/
theorem IsHomogeneous.mappingCone (hd : IsHomogeneous d 𝒜 𝒜 q) (he : IsHomogeneous e ℬ ℬ q)
    (hf : IsHomogeneous f 𝒜 ℬ 0) :
    IsHomogeneous (mappingCone d e f) (Graded.prod (Graded.shift 𝒜 q) ℬ)
      (Graded.prod (Graded.shift 𝒜 q) ℬ) q := by
  rw [isHomogeneous_def]
  intro p x hx
  rw [Graded.mem_prod, Graded.shift_apply] at hx
  rw [mappingCone_apply, Graded.mem_prod, Graded.shift_apply]
  refine ⟨neg_mem (hd.map_mem hx.1), add_mem ?_ (he.map_mem hx.2)⟩
  simpa using hf.map_mem hx.1

end Grading

end LinearMap
