/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.CategoryTheory.Abelian.Refinements

/-!
# Exact couples and their derived couples

An exact couple in an abelian category `C`, graded by an additive group `κ` (for instance
`κ = ℤ × ℤ`), consists of two families of objects `D x` and `E x` and three maps
`i : D x ⟶ D (x + a)`, `j : D x ⟶ E (x + b)` and `k : E x ⟶ D (x + c)` of degrees `a`, `b` and
`c`, exact at each vertex of the triangle `D → D → E → D`. Only the three composites `j ∘ i`,
`k ∘ j` and `i ∘ k` vanish; nothing forces `i ∘ i = 0`.

The composite `d = j ∘ k : E x ⟶ E (x + c + b)` squares to zero. The derived couple has
`D' = im i ⊆ D` and `E' = ker d / im d`, with the maps induced by `i`, by `i(u) ↦ [j(u)]` and by
`k`; its maps have degrees `a`, `b - a` and `c`. Iterating, the `r`-th page of the associated
spectral sequence is `E` of the `(r - 1)`-th derived couple, with differential of degree
`c + b - (r - 1) • a`. In the homological convention `a = (1, -1)`, `b = (0, 0)`, `c = (-1, 0)`
this is `(-r, r - 1)`.

The maps of a couple take as argument a proof of the equation between their source and target
indices, as in `ComplexShape.up'`; this keeps the objects of the derived couple, which sit at
shifted indices, free of casts. The derived couple is built in an arbitrary abelian category from
images, homology, `CategoryTheory.Abelian.monoLift` and `CategoryTheory.Abelian.epiDesc`, and its
exactness is proved by diagram chases up to refinements
(`CategoryTheory.ShortComplex.exact_iff_exact_up_to_refinements`).

## Main declarations

* `TauCeti.ExactCouple`: a graded exact couple.
* `TauCeti.ExactCouple.d`, `TauCeti.ExactCouple.eComplex`: the differential `d = j ∘ k` and the
  complex it makes of `E`.
* `TauCeti.ExactCouple.derived`: the derived couple.
* `TauCeti.ExactCouple.iterate`: the iterated derived couples.
* `TauCeti.ExactCouple.spectralSequence`: the spectral sequence of an exact couple, starting at
  the page `1`.
* `TauCeti.ExactCouple.isIso_i_of_isZero`: `i : D x ⟶ D (x + a)` is an isomorphism when
  `E (x - c)` and `E (x + a + b)` vanish; `TauCeti.ExactCouple.isIso_i_of_forall_isZero`: if `E`
  vanishes, every `i` is an isomorphism.

## References

* W. S. Massey, *Exact couples in algebraic topology I, II*, Ann. of Math. 56 (1952).
* J. M. Boardman, *Conditionally convergent spectral sequences*, §0.
-/

public noncomputable section

namespace TauCeti

open CategoryTheory Category Limits Preadditive

universe v u

/-- An exact couple in `C` graded by `κ`: families of objects `D x` and `E x` and maps
`i : D x ⟶ D y`, `j : D x ⟶ E y` and `k : E x ⟶ D y` defined when `x + a = y`, `x + b = y` and
`x + c = y` respectively, such that the triangle `D → D → E → D` is exact at every vertex. -/
structure ExactCouple (C : Type u) [Category.{v} C] [HasZeroMorphisms C] {κ : Type*} [Add κ]
    (a b c : κ) where
  /-- The objects `D x`. -/
  D : κ → C
  /-- The objects `E x`. -/
  E : κ → C
  /-- The map `i : D x ⟶ D y`, of degree `a`. -/
  i ⦃x y : κ⦄ (h : x + a = y) : D x ⟶ D y
  /-- The map `j : D x ⟶ E y`, of degree `b`. -/
  j ⦃x y : κ⦄ (h : x + b = y) : D x ⟶ E y
  /-- The map `k : E x ⟶ D y`, of degree `c`. -/
  k ⦃x y : κ⦄ (h : x + c = y) : E x ⟶ D y
  i_comp_j ⦃x y z : κ⦄ (hxy : x + a = y) (hyz : y + b = z) : i hxy ≫ j hyz = 0
  j_comp_k ⦃x y z : κ⦄ (hxy : x + b = y) (hyz : y + c = z) : j hxy ≫ k hyz = 0
  k_comp_i ⦃x y z : κ⦄ (hxy : x + c = y) (hyz : y + a = z) : k hxy ≫ i hyz = 0
  exact_ij ⦃x y z : κ⦄ (hxy : x + a = y) (hyz : y + b = z) :
    (ShortComplex.mk _ _ (i_comp_j hxy hyz)).Exact
  exact_jk ⦃x y z : κ⦄ (hxy : x + b = y) (hyz : y + c = z) :
    (ShortComplex.mk _ _ (j_comp_k hxy hyz)).Exact
  exact_ki ⦃x y z : κ⦄ (hxy : x + c = y) (hyz : y + a = z) :
    (ShortComplex.mk _ _ (k_comp_i hxy hyz)).Exact

namespace ExactCouple

attribute [reassoc (attr := simp)] i_comp_j j_comp_k k_comp_i

variable {C : Type u} [Category.{v} C]

section HasZeroMorphisms

variable [HasZeroMorphisms C] {κ : Type*} [Add κ] {a b c : κ} (X : ExactCouple C a b c)

/-- The differential `d = j ∘ k : E x ⟶ E y` of an exact couple, of degree `c + b`. -/
def d ⦃x y : κ⦄ (h : x + c + b = y) : X.E x ⟶ X.E y :=
  X.k rfl ≫ X.j h

/-- The differential `d` is `j ∘ k` through any intermediate index. -/
lemma d_eq ⦃x u y : κ⦄ (h : x + c + b = y) (hxu : x + c = u) (huy : u + b = y) :
    X.d h = X.k hxu ≫ X.j huy := by
  subst hxu
  rfl

@[reassoc (attr := simp)]
lemma d_comp_d ⦃x y z : κ⦄ (hxy : x + c + b = y) (hyz : y + c + b = z) :
    X.d hxy ≫ X.d hyz = 0 := by
  simp [d]

@[reassoc (attr := simp)]
lemma j_comp_d ⦃x y z : κ⦄ (hxy : x + b = y) (hyz : y + c + b = z) :
    X.j hxy ≫ X.d hyz = 0 := by
  simp [d]

@[reassoc (attr := simp)]
lemma d_comp_k ⦃x y z : κ⦄ (hxy : x + c + b = y) (hyz : y + c = z) :
    X.d hxy ≫ X.k hyz = 0 := by
  simp [d]

/-- The same exact couple, with the degree `b` of `j` rewritten along an equality `b = b'`. -/
@[expose, simps D E i k]
def ofDegreeEq {b' : κ} (hb : b = b') : ExactCouple C a b' c where
  D := X.D
  E := X.E
  i := X.i
  j _ _ h := X.j (hb ▸ h)
  k := X.k
  i_comp_j _ _ _ _ _ := X.i_comp_j _ _
  j_comp_k _ _ _ _ _ := X.j_comp_k _ _
  k_comp_i _ _ _ _ _ := X.k_comp_i _ _
  exact_ij _ _ _ _ _ := X.exact_ij _ _
  exact_jk _ _ _ _ _ := X.exact_jk _ _
  exact_ki _ _ _ _ _ := X.exact_ki _ _

/-- Changing the degree of `j` along reflexivity does not change the exact couple. -/
@[simp]
lemma ofDegreeEq_rfl : X.ofDegreeEq (rfl : b = b) = X :=
  (rfl)

@[simp]
lemma ofDegreeEq_j {b' : κ} (hb : b = b') ⦃x y : κ⦄ (h : x + b' = y) :
    (X.ofDegreeEq hb).j h = X.j (hb ▸ h) :=
  rfl

end HasZeroMorphisms

section Abelian

variable [Abelian C] {κ : Type*} [AddCommGroup κ] {a b c : κ} (X : ExactCouple C a b c)

/-- The map `i : D x ⟶ D y` is an isomorphism when `E (x - c)` and `E (y + b)` are zero. -/
lemma isIso_i_of_isZero ⦃x y : κ⦄ (h : x + a = y) (h₁ : IsZero (X.E (x - c)))
    (h₂ : IsZero (X.E (y + b))) : IsIso (X.i h) := by
  have : Mono (X.i h) := (X.exact_ki (sub_add_cancel x c) h).mono_g (h₁.eq_of_src _ _)
  have : Epi (X.i h) := (X.exact_ij h rfl).epi_f (h₂.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- If every `E x` is zero, every map `i` of the couple is an isomorphism. -/
lemma isIso_i_of_forall_isZero (hE : ∀ x, IsZero (X.E x)) ⦃x y : κ⦄ (h : x + a = y) :
    IsIso (X.i h) :=
  X.isIso_i_of_isZero h (hE _) (hE _)

/-- The short complex `E (y - (c + b)) ⟶ E y ⟶ E (y + (c + b))` of differentials `d`, whose
homology is the object `E' y` of the derived couple. -/
abbrev shortComplex (y : κ) : ShortComplex C :=
  ShortComplex.mk (X.d (show y - (c + b) + c + b = y by abel)) (X.d (add_assoc y c b))
    (X.d_comp_d _ _)

open scoped Classical in
/-- The objects `E x` with the differentials `d`, as a complex of shape `ComplexShape.up' v`
for any `v = c + b`. -/
@[expose]
def eComplex (v : κ) (hv : c + b = v) : HomologicalComplex C (ComplexShape.up' v) where
  X := X.E
  d x y := if h : x + v = y then X.d (by rw [add_assoc, hv]; exact h) else 0
  shape _ _ h := dite_eq_right h
  d_comp_d' x y z hxy hyz := by
    -- `(ComplexShape.up' v).Rel x y` is `x + v = y` by definition; `rw` needs the unfolded form.
    rw [dite_eq_left (show x + v = y from hxy), dite_eq_left (show y + v = z from hyz)]
    exact X.d_comp_d _ _

@[simp]
lemma eComplex_X (v : κ) (hv : c + b = v) (x : κ) : (X.eComplex v hv).X x = X.E x :=
  rfl

lemma eComplex_d (v : κ) (hv : c + b = v) ⦃x y : κ⦄ (h : x + v = y) (h' : x + c + b = y) :
    (X.eComplex v hv).d x y = X.d h' :=
  dite_eq_left h

/-- The homology of `TauCeti.ExactCouple.eComplex` is that of the short complexes
`TauCeti.ExactCouple.shortComplex`. -/
def eComplexHomologyIso (v : κ) (hv : c + b = v) (y : κ) :
    (X.eComplex v hv).homology y ≅ (X.shortComplex y).homology := by
  subst hv
  exact (X.eComplex _ rfl).homologyIsoSc' (y - (c + b)) y (y + (c + b))
    ((ComplexShape.up' _).prev_eq' (sub_add_cancel y _)) ((ComplexShape.up' _).next_eq' rfl) ≪≫
    ShortComplex.homologyMapIso
      (ShortComplex.isoMk (S₁ := (X.eComplex _ rfl).sc' (y - (c + b)) y (y + (c + b)))
        (S₂ := X.shortComplex y) (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simp [X.eComplex_d _ rfl (sub_add_cancel y _)
          (show y - (c + b) + c + b = y by abel)])
        (by simp [X.eComplex_d _ rfl rfl (add_assoc y c b)]))

lemma eComplex_iCycles_comp_shortComplex_g (v : κ) (hv : c + b = v) (y : κ) :
    (X.eComplex v hv).iCycles y ≫ (X.shortComplex y).g = 0 := by
  subst hv
  dsimp only
  rw [← X.eComplex_d _ rfl rfl (add_assoc y c b)]
  exact (X.eComplex _ rfl).iCycles_d _ _

/-- The isomorphism `TauCeti.ExactCouple.eComplexHomologyIso` sends the class of a cycle of
`TauCeti.ExactCouple.eComplex` to its class in the homology of
`TauCeti.ExactCouple.shortComplex`. -/
@[reassoc (attr := simp)]
lemma homologyπ_comp_eComplexHomologyIso_hom (v : κ) (hv : c + b = v) (y : κ) :
    (X.eComplex v hv).homologyπ y ≫ (X.eComplexHomologyIso v hv y).hom =
      (X.shortComplex y).liftCycles ((X.eComplex v hv).iCycles y)
        (X.eComplex_iCycles_comp_shortComplex_g v hv y) ≫ (X.shortComplex y).homologyπ := by
  subst hv
  simp only [eComplexHomologyIso, Iso.trans_hom, ShortComplex.homologyMapIso_hom]
  rw [HomologicalComplex.π_homologyIsoSc'_hom_assoc, ShortComplex.homologyπ_naturality, ← assoc]
  congr 1
  rw [← cancel_mono (X.shortComplex y).iCycles]
  refine Eq.trans ?_ ((X.shortComplex y).liftCycles_i _ _).symm
  rw [assoc, ShortComplex.cyclesMap_i, HomologicalComplex.cyclesIsoSc'_hom_iCycles_assoc]
  exact comp_id _

/-! ### The derived couple -/

/-- The object `D' y` of the derived couple: the image of `i : D (y - a) ⟶ D y`. -/
abbrev derivedD (y : κ) : C :=
  Abelian.image (X.i (sub_add_cancel y a))

/-- The inclusion `D' y ⟶ D y` of the image of `i`. -/
abbrev derivedDι (y : κ) : X.derivedD y ⟶ X.D y :=
  Abelian.image.ι _

/-- The object `E' y` of the derived couple: the homology of `d` at `E y`. -/
abbrev derivedE (y : κ) : C :=
  (X.shortComplex y).homology

/-- The corestriction `D x ⟶ D' y` of `i : D x ⟶ D y` to its image. -/
def toDerivedD ⦃x y : κ⦄ (h : x + a = y) : X.D x ⟶ X.derivedD y :=
  kernel.lift _ (X.i h) (by
    obtain rfl : x = y - a := eq_sub_of_add_eq h
    exact cokernel.condition _)

@[reassoc (attr := simp)]
lemma toDerivedD_ι ⦃x y : κ⦄ (h : x + a = y) : X.toDerivedD h ≫ X.derivedDι y = X.i h :=
  kernel.lift_ι _ _ _

/-- At the index `y - a`, the corestriction `TauCeti.ExactCouple.toDerivedD` is
`CategoryTheory.Abelian.factorThruImage`. -/
lemma toDerivedD_eq_factorThruImage (y : κ) :
    X.toDerivedD (sub_add_cancel y a) = Abelian.factorThruImage (X.i (sub_add_cancel y a)) := by
  simp [← cancel_mono (X.derivedDι y)]

instance ⦃x y : κ⦄ (h : x + a = y) : Epi (X.toDerivedD h) := by
  obtain rfl : x = y - a := eq_sub_of_add_eq h
  rw [toDerivedD_eq_factorThruImage]
  infer_instance

@[reassoc (attr := simp)]
lemma k_comp_toDerivedD ⦃x y z : κ⦄ (hxy : x + c = y) (hyz : y + a = z) :
    X.k hxy ≫ X.toDerivedD hyz = 0 := by
  simp [← cancel_mono (X.derivedDι z)]

@[reassoc (attr := simp)]
lemma derivedDι_comp_j (y : κ) ⦃z : κ⦄ (h : y + b = z) : X.derivedDι y ≫ X.j h = 0 := by
  simp [← cancel_epi (X.toDerivedD (sub_add_cancel y a))]

@[reassoc (attr := simp)]
lemma i_comp_cokernel_π_derivedDι ⦃x y : κ⦄ (h : x + a = y) :
    X.i h ≫ cokernel.π (X.derivedDι y) = 0 := by
  rw [← X.toDerivedD_ι h, assoc, cokernel.condition, comp_zero]

/-- The map `i' : D' x ⟶ D' y` of the derived couple, the restriction of `i`. -/
def derivedI ⦃x y : κ⦄ (h : x + a = y) : X.derivedD x ⟶ X.derivedD y :=
  Abelian.monoLift (X.derivedDι y) (X.derivedDι x ≫ X.i h) (by simp)

@[reassoc (attr := simp)]
lemma derivedI_ι ⦃x y : κ⦄ (h : x + a = y) :
    X.derivedI h ≫ X.derivedDι y = X.derivedDι x ≫ X.i h :=
  Abelian.monoLift_comp _ _ _

@[reassoc]
lemma toDerivedD_comp_derivedI ⦃w x y u : κ⦄ (hwx : w + a = x) (hxy : x + a = y)
    (hwu : w + a = u) (huy : u + a = y) :
    X.toDerivedD hwx ≫ X.derivedI hxy = X.i hwu ≫ X.toDerivedD huy := by
  obtain rfl : u = x := hwu.symm.trans hwx
  simp [← cancel_mono (X.derivedDι y)]

lemma j_comp_shortComplex_g ⦃x y : κ⦄ (h : x + b = y) : X.j h ≫ (X.shortComplex y).g = 0 :=
  X.j_comp_d _ _

/-- The class of `j(u)` vanishes for `u` in the kernel of the corestriction
`TauCeti.ExactCouple.toDerivedD`: such a `u` is killed by `i`, hence is `k(e)`, and then `j(u)` is
the boundary `d(e)`. -/
lemma kernel_ι_toDerivedD_comp_liftCycles_j_homologyπ ⦃w x y : κ⦄ (hwx : w + a = x)
    (hwy : w + b = y) :
    kernel.ι (X.toDerivedD hwx) ≫ (X.shortComplex y).liftCycles (X.j hwy)
      (X.j_comp_shortComplex_g hwy) ≫ (X.shortComplex y).homologyπ = 0 := by
  obtain ⟨A', π, _, e, he⟩ := (X.exact_ki (show y - (c + b) + c = w by rw [← hwy]; abel)
    hwx).exact_up_to_refinements _ (show kernel.ι _ ≫ X.i hwx = 0 by
      rw [← X.toDerivedD_ι hwx, kernel.condition_assoc, zero_comp])
  rw [← cancel_epi π, comp_zero, reassoc_of% he, ShortComplex.comp_liftCycles_assoc,
    ShortComplex.comp_liftCycles_assoc]
  exact (X.shortComplex y).liftCycles_homologyπ_eq_zero_of_boundary _ e
    (congrArg (e ≫ ·) (X.d_eq _ _ _).symm)

/-- The map `j' : D' x ⟶ E' y` of the derived couple, of degree `b'` with `b' + a = b`: it sends
`i(u)` to the class of `j(u)`. -/
def derivedJ {b' : κ} (hb : b' + a = b) ⦃x y : κ⦄ (h : x + b' = y) :
    X.derivedD x ⟶ X.derivedE y :=
  Abelian.epiDesc (X.toDerivedD (sub_add_cancel x a))
    ((X.shortComplex y).liftCycles (X.j (show x - a + b = y by rw [← h, ← hb]; abel))
      (X.j_comp_shortComplex_g _) ≫ (X.shortComplex y).homologyπ)
    (X.kernel_ι_toDerivedD_comp_liftCycles_j_homologyπ _ _)

@[reassoc]
lemma toDerivedD_comp_derivedJ {b' : κ} (hb : b' + a = b) ⦃w x y : κ⦄ (hwx : w + a = x)
    (h : x + b' = y) (hwy : w + b = y) :
    X.toDerivedD hwx ≫ X.derivedJ hb h =
      (X.shortComplex y).liftCycles (X.j hwy) (X.j_comp_shortComplex_g hwy) ≫
        (X.shortComplex y).homologyπ := by
  obtain rfl : w = x - a := eq_sub_of_add_eq hwx
  exact Abelian.comp_epiDesc _ _ _

@[reassoc (attr := simp)]
lemma iCycles_comp_k_comp_j ⦃x y z : κ⦄ (hxy : x + c = y) (hyz : y + b = z) :
    (X.shortComplex x).iCycles ≫ X.k hxy ≫ X.j hyz = 0 := by
  obtain rfl : z = x + (c + b) := by rw [← hyz, ← hxy, add_assoc]
  rw [← X.d_eq (add_assoc x c b) hxy hyz]
  exact (X.shortComplex x).iCycles_g

/-- The image of `k` on cycles of `d` lies in the image `D' y` of `i`: a cycle `e` has
`j(k(e)) = 0`, so `k(e)` is `i(u)`. -/
@[reassoc (attr := simp)]
lemma iCycles_comp_k_comp_cokernel_π_derivedDι ⦃x y : κ⦄ (h : x + c = y) :
    (X.shortComplex x).iCycles ≫ X.k h ≫ cokernel.π (X.derivedDι y) = 0 := by
  rw [← assoc]
  refine (CokernelCofork.IsColimit.comp_π_eq_zero_iff_up_to_refinements
    (cokernelIsCokernel _) _).2 ?_
  obtain ⟨A', π, _, u, hu⟩ := (X.exact_ij (sub_add_cancel y a) rfl).exact_up_to_refinements
    ((X.shortComplex x).iCycles ≫ X.k h) (by simp)
  exact ⟨A', π, inferInstance, u ≫ X.toDerivedD _, by simpa using hu⟩

/-- The map `k' : E' x ⟶ D' y` of the derived couple, induced by `k`. -/
def derivedK ⦃x y : κ⦄ (h : x + c = y) : X.derivedE x ⟶ X.derivedD y :=
  (X.shortComplex x).descHomology
    (Abelian.monoLift (X.derivedDι y) ((X.shortComplex x).iCycles ≫ X.k h) (by simp))
    (by simp [← cancel_mono (X.derivedDι y)])

@[reassoc (attr := simp)]
lemma homologyπ_derivedK_ι ⦃x y : κ⦄ (h : x + c = y) :
    (X.shortComplex x).homologyπ ≫ X.derivedK h ≫ X.derivedDι y =
      (X.shortComplex x).iCycles ≫ X.k h := by
  simp [derivedK]

@[reassoc (attr := simp)]
lemma derivedI_comp_derivedJ {b' : κ} (hb : b' + a = b) ⦃x y z : κ⦄ (hxy : x + a = y)
    (hyz : y + b' = z) : X.derivedI hxy ≫ X.derivedJ hb hyz = 0 := by
  rw [← cancel_epi (X.toDerivedD (sub_add_cancel x a)),
    X.toDerivedD_comp_derivedI_assoc (sub_add_cancel x a) hxy (sub_add_cancel x a) hxy,
    X.toDerivedD_comp_derivedJ hb hxy hyz (by rw [← hyz, ← hxy, ← hb]; abel), comp_zero,
    ShortComplex.comp_liftCycles_assoc]
  exact (X.shortComplex z).liftCycles_homologyπ_eq_zero_of_boundary _ 0 (by simp)

@[reassoc (attr := simp)]
lemma derivedJ_comp_derivedK {b' : κ} (hb : b' + a = b) ⦃x y z : κ⦄ (hxy : x + b' = y)
    (hyz : y + c = z) : X.derivedJ hb hxy ≫ X.derivedK hyz = 0 := by
  rw [← cancel_epi (X.toDerivedD (sub_add_cancel x a)), ← cancel_mono (X.derivedDι z)]
  simp [X.toDerivedD_comp_derivedJ_assoc hb (sub_add_cancel x a) hxy
    (by rw [← hxy, ← hb]; abel)]

@[reassoc (attr := simp)]
lemma derivedK_comp_derivedI ⦃x y z : κ⦄ (hxy : x + c = y) (hyz : y + a = z) :
    X.derivedK hxy ≫ X.derivedI hyz = 0 := by
  rw [← cancel_epi (X.shortComplex x).homologyπ, ← cancel_mono (X.derivedDι z)]
  simp

/-- Exactness of the derived couple at `D' y`, between `i'` and `j'`. -/
lemma derived_exact_ij {b' : κ} (hb : b' + a = b) ⦃x y z : κ⦄ (hxy : x + a = y)
    (hyz : y + b' = z) :
    (ShortComplex.mk _ _ (X.derivedI_comp_derivedJ hb hxy hyz)).Exact := by
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro A δ hδ
  dsimp at δ hδ
  have hxz : x + b = z := by rw [← hyz, ← hxy, ← hb]; abel
  -- Lift `δ` to `u₁ : A₁ ⟶ D x`.
  obtain ⟨A₁, π₁, _, u₁, hu₁⟩ := surjective_up_to_refinements_of_epi (X.toDerivedD hxy) δ
  -- Then `j(u₁)` is a boundary `d(e)`.
  have h₁ : (X.shortComplex z).liftCycles (u₁ ≫ X.j hxz) (by simp) ≫
      (X.shortComplex z).homologyπ = 0 := by
    rw [← ShortComplex.comp_liftCycles (hk := X.j_comp_shortComplex_g hxz), assoc,
      ← X.toDerivedD_comp_derivedJ hb hxy hyz hxz,
      ← reassoc_of% hu₁, hδ, comp_zero]
  obtain ⟨A₂, π₂, _, e, he⟩ :=
    ((X.shortComplex z).liftCycles_comp_homologyπ_eq_zero_iff_up_to_refinements _ _).1 h₁
  have hex : z - (c + b) + c = x := by rw [← hxz]; abel
  -- So `u₁ - k(e)` is killed by `j`, hence is `i(u₀)`.
  obtain ⟨A₃, π₃, _, u₀, hu₀⟩ := (X.exact_ij (sub_add_cancel x a) hxz).exact_up_to_refinements
    (π₂ ≫ u₁ - e ≫ X.k hex) (by
      dsimp at he ⊢
      rw [sub_comp, assoc, he, X.d_eq _ hex hxz, assoc, sub_self])
  refine ⟨A₃, π₃ ≫ π₂ ≫ π₁, inferInstance, u₀ ≫ X.toDerivedD (sub_add_cancel x a), ?_⟩
  dsimp at hu₀ ⊢
  simp only [assoc]
  rw [X.toDerivedD_comp_derivedI (sub_add_cancel x a) hxy (sub_add_cancel x a) hxy,
    ← reassoc_of% hu₀]
  simp [hu₁]

/-- Exactness of the derived couple at `E' y`, between `j'` and `k'`. -/
lemma derived_exact_jk {b' : κ} (hb : b' + a = b) ⦃x y z : κ⦄ (hxy : x + b' = y)
    (hyz : y + c = z) :
    (ShortComplex.mk _ _ (X.derivedJ_comp_derivedK hb hxy hyz)).Exact := by
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro A γ hγ
  dsimp at γ hγ
  -- Represent `γ` by a cycle `e : A₁ ⟶ E y`.
  obtain ⟨A₁, π₁, _, e, he, hγe⟩ := (X.shortComplex y).eq_liftCycles_homologyπ_up_to_refinements γ
  -- Then `k(e) = 0`, so `e` is `j(u)`.
  have hek : e ≫ X.k hyz = 0 := by
    have : (X.shortComplex y).liftCycles e he ≫ (X.shortComplex y).homologyπ ≫
        X.derivedK hyz ≫ X.derivedDι z = 0 := by
      rw [← assoc, ← hγe]
      simp [reassoc_of% hγ]
    simpa using this
  have hxy' : x - a + b = y := by rw [← hxy, ← hb]; abel
  obtain ⟨A₂, π₂, _, u, hu⟩ := (X.exact_jk hxy' hyz).exact_up_to_refinements e hek
  refine ⟨A₂, π₂ ≫ π₁, inferInstance, u ≫ X.toDerivedD (sub_add_cancel x a), ?_⟩
  dsimp at hu ⊢
  simp only [assoc]
  rw [hγe, X.toDerivedD_comp_derivedJ hb (sub_add_cancel x a) hxy hxy',
    ShortComplex.comp_liftCycles_assoc, ShortComplex.comp_liftCycles_assoc]
  simp only [hu]

/-- Exactness of the derived couple at `D' y`, between `k'` and `i'`. -/
lemma derived_exact_ki ⦃x y z : κ⦄ (hxy : x + c = y) (hyz : y + a = z) :
    (ShortComplex.mk _ _ (X.derivedK_comp_derivedI hxy hyz)).Exact := by
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro A δ hδ
  dsimp at δ hδ
  -- The image `δ` in `D y` is killed by `i`, so it is `k(e)`.
  obtain ⟨A₁, π₁, _, e, he⟩ := (X.exact_ki hxy hyz).exact_up_to_refinements
    (δ ≫ X.derivedDι y) (by rw [assoc, ← derivedI_ι, reassoc_of% hδ, zero_comp])
  -- The element `e` is a cycle, since `j` kills the image of `i`.
  have hed : e ≫ (X.shortComplex x).g = 0 := by
    dsimp at he ⊢
    rw [X.d_eq _ hxy (by rw [← hxy, add_assoc]), ← assoc, ← he]
    simp
  refine ⟨A₁, π₁, inferInstance,
    (X.shortComplex x).liftCycles e hed ≫ (X.shortComplex x).homologyπ, ?_⟩
  dsimp at he ⊢
  rw [← cancel_mono (X.derivedDι y)]
  simp [he]

/-- The derived couple of an exact couple: `D' = im i`, `E' = ker d / im d`, with the maps
`i'`, `j'` and `k'` induced by `i`, by `i(u) ↦ [j(u)]` and by `k`. The map `j'` has degree `b'`
for `b' + a = b`. -/
@[expose]
def derived (b' : κ) (hb : b' + a = b) : ExactCouple C a b' c where
  D := X.derivedD
  E := X.derivedE
  i := X.derivedI
  j := X.derivedJ hb
  k := X.derivedK
  i_comp_j := X.derivedI_comp_derivedJ hb
  j_comp_k := X.derivedJ_comp_derivedK hb
  k_comp_i := X.derivedK_comp_derivedI
  exact_ij := X.derived_exact_ij hb
  exact_jk := X.derived_exact_jk hb
  exact_ki := X.derived_exact_ki

section Derived

variable (b' : κ) (hb : b' + a = b)

@[simp] lemma derived_D : (X.derived b' hb).D = X.derivedD := rfl
@[simp] lemma derived_E : (X.derived b' hb).E = X.derivedE := rfl
@[simp] lemma derived_i : (X.derived b' hb).i = X.derivedI := rfl
@[simp] lemma derived_j : (X.derived b' hb).j = X.derivedJ hb := rfl
@[simp] lemma derived_k : (X.derived b' hb).k = X.derivedK := rfl

end Derived

/-- If `E y` is zero, so is the object `E' y` of the derived couple. -/
lemma isZero_derivedE {y : κ} (hy : IsZero (X.E y)) : IsZero (X.derivedE y) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ hy

/-! ### The spectral sequence of an exact couple -/

/-- The `n`-th derived couple of an exact couple; its map `j` has degree `b - n • a`. -/
@[expose]
def iterate : (n : ℕ) → ExactCouple C a (b - n • a) c
  | 0 => X.ofDegreeEq (by simp)
  | n + 1 => (iterate n).derived _ (by rw [succ_nsmul]; abel)

@[simp]
lemma iterate_zero_E : (X.iterate 0).E = X.E :=
  rfl

@[simp]
lemma iterate_zero_D : (X.iterate 0).D = X.D :=
  rfl

@[simp]
lemma iterate_zero_i ⦃x y : κ⦄ (h : x + a = y) : (X.iterate 0).i h = X.i h :=
  rfl

@[simp]
lemma iterate_zero_k ⦃x y : κ⦄ (h : x + c = y) : (X.iterate 0).k h = X.k h :=
  rfl

lemma iterate_succ (n : ℕ) :
    X.iterate (n + 1) = (X.iterate n).derived _ (by rw [succ_nsmul]; abel) :=
  rfl

lemma iterate_E_eq_derivedE ⦃n m : ℕ⦄ (h : n + 1 = m) (y : κ) :
    (X.iterate m).E y = (X.iterate n).derivedE y := by
  subst h
  rfl

/-- If `E y` is zero, so is `E y` of every iterated derived couple. -/
lemma isZero_iterate_E (n : ℕ) {y : κ} (hy : IsZero (X.E y)) :
    IsZero ((X.iterate n).E y) := by
  induction n with
  | zero => exact hy
  | succ n ih => exact (X.iterate n).isZero_derivedE ih

/-- The degree of the differential of the `(r - 1)`-th derived couple, written as in the page `r`
of `TauCeti.ExactCouple.spectralSequence`. -/
lemma add_sub_toNat_smul_eq (r : ℤ) (hr : 1 ≤ r) :
    c + (b - (r - 1).toNat • a) = c + b - (r - 1) • a := by
  rw [← natCast_zsmul, Int.toNat_of_nonneg (by omega)]
  abel

/-- The spectral sequence of an exact couple, starting at the page `1`: its `r`-th page is `E`
of the `(r - 1)`-th derived couple, with the differential `d = j ∘ k` of that couple, of degree
`c + b - (r - 1) • a`. -/
@[expose]
def spectralSequence :
    SpectralSequence C (fun r ↦ ComplexShape.up' (c + b - (r - 1) • a)) 1 where
  page r hr := (X.iterate (r - 1).toNat).eComplex _ (add_sub_toNat_smul_eq r hr)
  iso r r' y hrr' hr := (X.iterate (r - 1).toNat).eComplexHomologyIso _ _ y ≪≫
    eqToIso (X.iterate_E_eq_derivedE (by omega) y).symm

/-- The page `r` of the spectral sequence of an exact couple is the complex
`TauCeti.ExactCouple.eComplex` of the `(r - 1)`-th derived couple. -/
lemma spectralSequence_page (r : ℤ) (hr : 1 ≤ r) :
    X.spectralSequence.page r hr =
      (X.iterate (r - 1).toNat).eComplex _ (add_sub_toNat_smul_eq r hr) :=
  rfl

@[simp]
lemma spectralSequence_page_X (r : ℤ) (hr : 1 ≤ r) (y : κ) :
    (X.spectralSequence.page r hr).X y = (X.iterate (r - 1).toNat).E y :=
  rfl

lemma spectralSequence_page_d (r : ℤ) (hr : 1 ≤ r) ⦃x y : κ⦄
    (h : x + (c + b - (r - 1) • a) = y) (h' : x + c + (b - (r - 1).toNat • a) = y) :
    (X.spectralSequence.page r hr).d x y = (X.iterate (r - 1).toNat).d h' := by
  dsimp only [spectralSequence]
  exact eComplex_d _ _ _ h h'

/-- The first page of the spectral sequence of an exact couple is `E`. -/
lemma spectralSequence_page_one_X (y : κ) : (X.spectralSequence.page 1).X y = X.E y :=
  rfl

/-- The differential of the first page of the spectral sequence of an exact couple is `d`. -/
lemma spectralSequence_page_one_d ⦃x y : κ⦄ (h : x + c + b = y) :
    (X.spectralSequence.page 1).d x y = X.d h :=
  X.spectralSequence_page_d 1 le_rfl (by rw [← h]; simp [add_assoc]) (by simpa using h)

/-- The homology isomorphisms of the spectral sequence of an exact couple are the isomorphisms
`TauCeti.ExactCouple.eComplexHomologyIso` of the derived couples, up to the identifications of the
pages given by `TauCeti.ExactCouple.spectralSequence_page`. -/
lemma spectralSequence_iso_hom (r r' : ℤ) (y : κ) (hrr' : r + 1 = r') (hr : 1 ≤ r) :
    (X.spectralSequence.iso r r' y hrr' hr).hom =
      eqToHom (by rw [X.spectralSequence_page r hr]) ≫
        ((X.iterate (r - 1).toNat).eComplexHomologyIso (c + b - (r - 1) • a)
          (add_sub_toNat_smul_eq r hr) y).hom ≫
        eqToHom ((X.iterate_E_eq_derivedE (n := (r - 1).toNat) (m := (r' - 1).toNat) (by omega)
          y).symm.trans (X.spectralSequence_page_X r' (by omega) y).symm) := by
  dsimp only [spectralSequence, Iso.trans_hom, eqToIso.hom]
  exact (id_comp _).symm

/-- If `E y` is zero, so is the object at `y` of every page of the spectral sequence. In
particular, if every `E x` is zero, every page of the spectral sequence is zero. -/
lemma isZero_spectralSequence_page_X (r : ℤ) (hr : 1 ≤ r) {y : κ} (hy : IsZero (X.E y)) :
    IsZero ((X.spectralSequence.page r hr).X y) :=
  X.isZero_iterate_E _ hy

end Abelian

end ExactCouple

end TauCeti
