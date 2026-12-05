/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import TauCeti.Algebra.Category.CommAlgCat.Away.Basic
public import TauCeti.Algebra.Category.CommAlgCat.Quotient
public import TauCeti.CategoryTheory.Subfunctor.Representable
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# The affine subfunctors `V(I)` and `D(I)`

For a commutative `R`-algebra `A` and an ideal `I` of `A`, this file defines the closed
subfunctor `V(I)` and the open subfunctor `D(I)` of the functor of points
`h_A = yoneda.obj (op A)` on the algebraic affine site `(CommAlgCat R)ᵒᵖ`. An `A`-point
`φ : A ⟶ B` lies in `V(I)` when `φ` kills `I`, and in `D(I)` when `φ` maps `I` onto the unit
ideal of `B`.

## Main results

* `closedSubfunctorIso`: `V(I)` is represented by `A ⧸ I`, compatibly with the inclusion into
  `h_A` (`closedSubfunctorIso_hom_ι`).
* `openSubfunctorAwayIso`: `D(f)` is represented by `A[1/f]`, compatibly with the inclusion
  (`openSubfunctorAwayIso_hom_ι`).
* `mem_iSup_openSubfunctor_span_singleton_iff`: the presheaf union of the principal opens `D(f)`,
  `f ∈ I`, consists of the points sending some `f ∈ I` to a unit.
* `exists_finset_of_mem_openSubfunctor`: for a point of `D(I)` there are finitely many `f ∈ I`
  whose images generate the unit ideal of the test algebra (the algebraic input for covering
  `D(I)` by the principal opens `D(f)`; the Zariski cover is
  `sieveOfSection_iSup_openSubfunctor_mem_zariskiTopology` in `AffineSubfunctor/Zariski.lean`).
* Lattice laws: `closedSubfunctor_sup`, `sup_closedSubfunctor_le`, `closedSubfunctor_inf_le_iff`,
  `openSubfunctor_mul`, `openSubfunctor_top`, `mem_closedSubfunctor_top_iff`,
  `mem_openSubfunctor_bot_iff`.
* `openSubfunctor_eq_iff`: `D(I) = D(J)` if and only if `I.radical = J.radical`, while
  `closedSubfunctor_inj`: `V(I) = V(J)` if and only if `I = J`.
* `preimage_closedSubfunctor`, `preimage_openSubfunctor`: base change along `ψ : A ⟶ A'`.
* `exists_closedSubfunctor_eq_sup_iff`: the presheaf union `V(I) ⊔ V(J)` is closed only when
  `I` and `J` are comparable.
* Checks on `k[x, y]` and `k[x]`: `quotientMk_mem_closedSubfunctor_xy`,
  `quotientMk_notMem_sup_closedSubfunctor_x_y`, `not_exists_closedSubfunctor_eq_sup_x_y`,
  `openSubfunctor_X_eq_X_sq`, `closedSubfunctor_X_ne_X_sq`.

The statements involving the algebraic Zariski topology (the cover of `D(I)` by the `D(f)`, the
non-representability of `D(2, x) ⊆ h_{ℤ[x]}`, and the failure of the sheafified `V(x) ⊔ V(y)` to
be closed) are in `TauCeti.AlgebraicGeometry.FunctorOfPoints.AffineSubfunctor.Zariski`. The
statement that `D(I ⊔ J)` is the Zariski-sheaf union of `D(I)` and `D(J)` is not treated here.

## References

* N. P. Strickland, *Formal schemes and formal groups*, §2.3, arXiv:math/0011121.
-/

public section

open CategoryTheory Opposite

universe u

namespace TauCeti.FunctorOfPoints

open _root_.CommAlgCat Subfunctor

variable {R : Type u} [CommRing R]

/-! ### The closed subfunctor `V(I)` -/

section Closed

variable (A : CommAlgCat.{u} R) (I : Ideal A)

/-- The closed subfunctor `V(I) ⊆ h_A`, whose `B`-points are the algebra maps `A ⟶ B`
killing `I`. -/
def closedSubfunctor : Subfunctor (yoneda.obj (op A)) where
  obj B := {φ | ∀ a ∈ I, φ.unop.hom a = 0}
  map i φ hφ a ha := by
    simp [hφ a ha]

variable {A I}

/- The membership lemmas are not `simp` lemmas: `simp` first rewrites the implicit type
`(yoneda.obj (op A)).obj (op (op B))` of the membership by `yoneda_obj_obj`, after which they no
longer apply. Use them with `rw`. -/

/-- A point `φ : A ⟶ B` lies in `V(I)` when it kills `I`. -/
theorem mem_closedSubfunctor_iff {B : CommAlgCat.{u} R} (φ : A ⟶ B) :
    φ.op ∈ (closedSubfunctor A I).obj (op (op B)) ↔ ∀ a ∈ I, φ.hom a = 0 :=
  Iff.rfl

/-- A point `φ : A ⟶ B` lies in `V(I)` when `I ≤ ker φ`. -/
theorem mem_closedSubfunctor_iff_le_ker {B : CommAlgCat.{u} R} (φ : A ⟶ B) :
    φ.op ∈ (closedSubfunctor A I).obj (op (op B)) ↔ I ≤ RingHom.ker φ.hom := by
  simp only [mem_closedSubfunctor_iff, IsMemLE.le_iff_mem_imp_mem, RingHom.mem_ker]

/-- `V(f)` consists of the points killing `f`. -/
theorem mem_closedSubfunctor_span_singleton_iff {f : A} {B : CommAlgCat.{u} R} (φ : A ⟶ B) :
    φ.op ∈ (closedSubfunctor A (Ideal.span {f})).obj (op (op B)) ↔ φ.hom f = 0 := by
  rw [mem_closedSubfunctor_iff_le_ker, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]

/-- The quotient point `A ⟶ A ⧸ K` lies in `V(I)` exactly when `I ≤ K`. -/
theorem quotientMk_mem_closedSubfunctor_iff {K : Ideal A} :
    (quotientMk K).op ∈ (closedSubfunctor A I).obj (op (op (CommAlgCat.of R (A ⧸ K)))) ↔
      I ≤ K := by
  rw [mem_closedSubfunctor_iff_le_ker, hom_quotientMk, ← RingHom.ker_coe_toRingHom,
    Ideal.Quotient.mkₐ_ker]

/-- `V(I)` is the range of `h_{A ⧸ I} ⟶ h_A`. -/
theorem closedSubfunctor_eq_range :
    closedSubfunctor A I = Subfunctor.range (yoneda.map (quotientMk I).op) := by
  refine eq_iff_forall_op_mem.2 fun B φ ↦ ?_
  rw [mem_range_yoneda_map_op_iff, mem_closedSubfunctor_iff]
  refine ⟨fun h ↦ ⟨CommAlgCat.ofHom (Ideal.Quotient.liftₐ I φ.hom h), ?_⟩, ?_⟩
  · apply CommAlgCat.hom_ext
    rw [CommAlgCat.hom_comp, hom_quotientMk, CommAlgCat.hom_ofHom, Ideal.Quotient.liftₐ_comp]
  · rintro ⟨ψ, rfl⟩ a ha
    simp [Ideal.Quotient.eq_zero_iff_mem.2 ha]

variable (A I) in
/-- `V(I)` is represented by `A ⧸ I`. -/
noncomputable def closedSubfunctorIso :
    yoneda.obj (op (CommAlgCat.of R (A ⧸ I))) ≅ (closedSubfunctor A I).toFunctor :=
  Subfunctor.isoOfRangeEq _ closedSubfunctor_eq_range.symm

/-- The representation of `V(I)` by `A ⧸ I` is compatible with the inclusions into `h_A`. -/
@[reassoc (attr := simp)]
theorem closedSubfunctorIso_hom_ι :
    (closedSubfunctorIso A I).hom ≫ (closedSubfunctor A I).ι =
      yoneda.map (quotientMk I).op :=
  Subfunctor.isoOfRangeEq_hom_ι _ _

/-- Enlarging the ideal shrinks the closed subfunctor. -/
theorem closedSubfunctor_anti {I J : Ideal A} (h : I ≤ J) :
    closedSubfunctor A J ≤ closedSubfunctor A I :=
  le_iff_forall_op_mem.2 fun _ _ hφ a ha ↦ hφ a (h ha)

variable (A) in
/-- `I ↦ V(I)` is antitone. -/
theorem closedSubfunctor_antitone : Antitone (closedSubfunctor A) :=
  fun _ _ ↦ closedSubfunctor_anti

/-- `V(I) ⊆ V(J)` if and only if `J ≤ I`. -/
@[simp]
theorem closedSubfunctor_le_iff {I J : Ideal A} :
    closedSubfunctor A I ≤ closedSubfunctor A J ↔ J ≤ I := by
  refine ⟨fun h ↦ ?_, closedSubfunctor_anti⟩
  rw [← quotientMk_mem_closedSubfunctor_iff]
  exact le_iff_forall_op_mem.1 h _ _ (quotientMk_mem_closedSubfunctor_iff.2 le_rfl)

/-- Closed subfunctors of `h_A` determine their ideals. -/
@[simp]
theorem closedSubfunctor_inj {I J : Ideal A} :
    closedSubfunctor A I = closedSubfunctor A J ↔ I = J := by
  simp only [le_antisymm_iff, closedSubfunctor_le_iff]
  exact and_comm

/-- `I ↦ V(I)` is injective. -/
theorem closedSubfunctor_injective : Function.Injective (closedSubfunctor A) :=
  fun _ _ h ↦ closedSubfunctor_inj.1 h

/-- `V(I) ⊓ V(J) = V(I ⊔ J)`. -/
theorem closedSubfunctor_sup (I J : Ideal A) :
    closedSubfunctor A (I ⊔ J) = closedSubfunctor A I ⊓ closedSubfunctor A J := by
  refine eq_iff_forall_op_mem.2 fun B φ ↦ ?_
  rw [Subfunctor.min_obj, Set.mem_inter_iff, mem_closedSubfunctor_iff_le_ker,
    mem_closedSubfunctor_iff_le_ker, mem_closedSubfunctor_iff_le_ker, sup_le_iff]

@[simp]
theorem closedSubfunctor_bot : closedSubfunctor A ⊥ = ⊤ :=
  eq_iff_forall_op_mem.2 fun _ φ ↦ iff_true_intro <|
    (mem_closedSubfunctor_iff φ).2 fun a ha ↦ by
    rw [(Submodule.mem_bot A).1 ha, map_zero]

/-- `V(⊤)` is empty on nonzero test algebras. -/
theorem mem_closedSubfunctor_top_iff {B : CommAlgCat.{u} R} (φ : A ⟶ B) :
    φ.op ∈ (closedSubfunctor A ⊤).obj (op (op B)) ↔ Subsingleton B := by
  rw [mem_closedSubfunctor_iff_le_ker, top_le_iff, Ideal.eq_top_iff_one, RingHom.mem_ker,
    map_one, eq_comm, subsingleton_iff_zero_eq_one]

/-- The presheaf union `V(I) ⊔ V(J)` is contained in `V(I ⊓ J)`. -/
theorem sup_closedSubfunctor_le (I J : Ideal A) :
    closedSubfunctor A I ⊔ closedSubfunctor A J ≤ closedSubfunctor A (I ⊓ J) :=
  sup_le (closedSubfunctor_anti inf_le_left) (closedSubfunctor_anti inf_le_right)

/-- `V(I ⊓ J) ⊆ V(I * J)`. -/
theorem closedSubfunctor_inf_le_mul (I J : Ideal A) :
    closedSubfunctor A (I ⊓ J) ≤ closedSubfunctor A (I * J) :=
  closedSubfunctor_anti Ideal.mul_le_inf

/-- `V(I ⊓ J)` is the join of `V(I)` and `V(J)` among closed subfunctors of `h_A`. -/
theorem closedSubfunctor_inf_le_iff (I J K : Ideal A) :
    closedSubfunctor A (I ⊓ J) ≤ closedSubfunctor A K ↔
      closedSubfunctor A I ≤ closedSubfunctor A K ∧
        closedSubfunctor A J ≤ closedSubfunctor A K := by
  simp only [closedSubfunctor_le_iff, le_inf_iff]

/-- The presheaf union `V(I) ⊔ V(J)` is a closed subfunctor only when `I` and `J` are
comparable: the quotient point `A ⟶ A ⧸ (I ⊓ J)` lies in every closed subfunctor containing
both, but in `V(I) ⊔ V(J)` only when `I ≤ J` or `J ≤ I`. -/
theorem exists_closedSubfunctor_eq_sup_iff (I J : Ideal A) :
    (∃ K, closedSubfunctor A K = closedSubfunctor A I ⊔ closedSubfunctor A J) ↔
      I ≤ J ∨ J ≤ I := by
  constructor
  · rintro ⟨K, hK⟩
    have hle : closedSubfunctor A (I ⊓ J) ≤ closedSubfunctor A K := by
      rw [closedSubfunctor_inf_le_iff, hK]
      exact ⟨le_sup_left, le_sup_right⟩
    have hmem := le_iff_forall_op_mem.1 (hK ▸ hle) _ _
      (quotientMk_mem_closedSubfunctor_iff (I := I ⊓ J) (K := I ⊓ J) |>.2 le_rfl)
    rw [Subfunctor.max_obj, Set.mem_union] at hmem
    rcases hmem with h | h
    · exact .inl (le_inf_iff.1 (quotientMk_mem_closedSubfunctor_iff.1 h)).2
    · exact .inr (le_inf_iff.1 (quotientMk_mem_closedSubfunctor_iff.1 h)).1
  · rintro (h | h)
    · exact ⟨I, (sup_eq_left.2 (closedSubfunctor_anti h)).symm⟩
    · exact ⟨J, (sup_eq_right.2 (closedSubfunctor_anti h)).symm⟩

/-- Base change of `V(I)` along `ψ : A ⟶ A'` is `V(ψ_* I)`. -/
theorem preimage_closedSubfunctor {A' : CommAlgCat.{u} R} (ψ : A ⟶ A') (I : Ideal A) :
    (closedSubfunctor A I).preimage (yoneda.map ψ.op) =
      closedSubfunctor A' (I.map ψ.hom) := by
  refine eq_iff_forall_op_mem.2 fun B φ ↦ ?_
  rw [op_mem_preimage_yoneda_map_op_iff, mem_closedSubfunctor_iff_le_ker,
    mem_closedSubfunctor_iff_le_ker, Ideal.map_le_iff_le_comap, CommAlgCat.hom_comp,
    AlgHom.comap_ker]

end Closed

/-! ### The open subfunctor `D(I)` -/

section Open

variable (A : CommAlgCat.{u} R) (I : Ideal A)

/-- The open subfunctor `D(I) ⊆ h_A`, whose `B`-points are the algebra maps `A ⟶ B` sending
`I` onto the unit ideal of `B`. -/
def openSubfunctor : Subfunctor (yoneda.obj (op A)) where
  obj B := {φ | I.map φ.unop.hom = ⊤}
  map {B C} i φ hφ := by
    rw [Set.mem_ofPred_eq] at hφ
    rw [Set.mem_preimage, Set.mem_ofPred_eq, unop_yoneda_obj_op_map, CommAlgCat.hom_comp,
      ← Ideal.map_mapₐ, hφ, Ideal.map_top]

variable {A I}

/-- A point `φ : A ⟶ B` lies in `D(I)` when `φ` sends `I` to the unit ideal. -/
theorem mem_openSubfunctor_iff {B : CommAlgCat.{u} R} (φ : A ⟶ B) :
    φ.op ∈ (openSubfunctor A I).obj (op (op B)) ↔ I.map φ.hom = ⊤ :=
  Iff.rfl

/-- Enlarging the ideal enlarges the open subfunctor. -/
theorem openSubfunctor_mono {I J : Ideal A} (h : I ≤ J) :
    openSubfunctor A I ≤ openSubfunctor A J :=
  le_iff_forall_op_mem.2 fun _ φ hφ ↦ (mem_openSubfunctor_iff φ).2 <| top_le_iff.1 <|
    ((mem_openSubfunctor_iff φ).1 hφ).ge.trans (Ideal.map_mono h)

variable (A) in
/-- `I ↦ D(I)` is monotone. -/
theorem openSubfunctor_monotone : Monotone (openSubfunctor A) :=
  fun _ _ ↦ openSubfunctor_mono

/-- `D(f)` consists of the points sending `f` to a unit. -/
theorem mem_openSubfunctor_span_singleton_iff {f : A} {B : CommAlgCat.{u} R} (φ : A ⟶ B) :
    φ.op ∈ (openSubfunctor A (Ideal.span {f})).obj (op (op B)) ↔ IsUnit (φ.hom f) := by
  rw [mem_openSubfunctor_iff, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top]

/-- A point lies in the presheaf union of the principal opens `D(f)`, `f ∈ I`, exactly when it
sends some `f ∈ I` to a unit. -/
theorem mem_iSup_openSubfunctor_span_singleton_iff {I : Ideal A} {B : CommAlgCat.{u} R}
    (φ : A ⟶ B) :
    φ.op ∈ (⨆ f : I, openSubfunctor A (Ideal.span {(f : A)})).obj (op (op B)) ↔
      ∃ f ∈ I, IsUnit (φ.hom f) := by
  rw [Subfunctor.iSup_obj, Set.mem_iUnion]
  exact ⟨fun ⟨f, h⟩ ↦ ⟨f, f.property, (mem_openSubfunctor_span_singleton_iff φ).1 h⟩,
    fun ⟨f, hf, h⟩ ↦ ⟨⟨f, hf⟩, (mem_openSubfunctor_span_singleton_iff φ).2 h⟩⟩

@[simp]
theorem openSubfunctor_top : openSubfunctor A ⊤ = ⊤ :=
  eq_iff_forall_op_mem.2 fun _ φ ↦
    iff_true_intro <| (mem_openSubfunctor_iff φ).2 (Ideal.map_top φ.hom)

/-- `D(⊥)` is empty on nonzero test algebras. -/
theorem mem_openSubfunctor_bot_iff {B : CommAlgCat.{u} R} (φ : A ⟶ B) :
    φ.op ∈ (openSubfunctor A ⊥).obj (op (op B)) ↔ Subsingleton B := by
  rw [mem_openSubfunctor_iff, Ideal.map_bot, subsingleton_iff_bot_eq_top,
    Submodule.subsingleton_iff]

/-- `D(I) ⊓ D(J) = D(I * J)`. -/
theorem openSubfunctor_mul (I J : Ideal A) :
    openSubfunctor A (I * J) = openSubfunctor A I ⊓ openSubfunctor A J := by
  refine eq_iff_forall_op_mem.2 fun B φ ↦ ?_
  rw [Subfunctor.min_obj, Set.mem_inter_iff, mem_openSubfunctor_iff, mem_openSubfunctor_iff,
    mem_openSubfunctor_iff, Ideal.map_mul]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂, Ideal.top_mul]⟩
  · exact top_le_iff.1 (h.ge.trans Ideal.mul_le_left)
  · exact top_le_iff.1 (h.ge.trans Ideal.mul_le_right)

/-- `D(I) ⊔ D(J) ⊆ D(I ⊔ J)` as presheaves. -/
theorem sup_openSubfunctor_le (I J : Ideal A) :
    openSubfunctor A I ⊔ openSubfunctor A J ≤ openSubfunctor A (I ⊔ J) :=
  sup_le (openSubfunctor_mono le_sup_left) (openSubfunctor_mono le_sup_right)

/-- `D(I) ⊆ D(J)` if and only if `I ⊆ √J`. -/
@[simp]
theorem openSubfunctor_le_iff {I J : Ideal A} :
    openSubfunctor A I ≤ openSubfunctor A J ↔ I ≤ J.radical := by
  constructor
  · intro h
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨hJP, hP⟩ f hf ↦ ?_
    by_contra hfP
    let φ : A ⟶ CommAlgCat.of R (Localization.AtPrime P) :=
      CommAlgCat.ofHom (IsScalarTower.toAlgHom R A (Localization.AtPrime P))
    have hI : φ.op ∈ (openSubfunctor A I).obj (op (op (CommAlgCat.of R _))) :=
      le_iff_forall_op_mem.1 (openSubfunctor_mono ((Ideal.span_singleton_le_iff_mem I).2 hf)) _ _
        ((mem_openSubfunctor_span_singleton_iff φ).2 (by
          simpa [φ] using (IsLocalization.AtPrime.isUnit_to_map_iff _ P f).2 hfP))
    have hJ := le_iff_forall_op_mem.1 h _ _ hI
    rw [mem_openSubfunctor_iff] at hJ
    refine (IsLocalRing.maximalIdeal.isMaximal (Localization.AtPrime P)).ne_top (top_le_iff.1 ?_)
    rw [← hJ, ← IsLocalization.AtPrime.map_eq_maximalIdeal P (Localization.AtPrime P)]
    exact Ideal.map_mono hJP
  · intro h
    refine le_iff_forall_op_mem.2 fun B φ hφ ↦ ?_
    rw [mem_openSubfunctor_iff] at hφ ⊢
    by_contra hne
    obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal _ hne
    have hJ : J.radical ≤ M.comap φ.hom :=
      (Ideal.IsPrime.radical_le_iff (hM.isPrime.comap φ.hom)).2
        (Ideal.map_le_iff_le_comap.1 hJM)
    exact hM.ne_top (top_le_iff.1 (hφ ▸ Ideal.map_le_iff_le_comap.2 (h.trans hJ)))

/-- Open subfunctors of `h_A` see exactly the radicals of their ideals. -/
@[simp]
theorem openSubfunctor_eq_iff {I J : Ideal A} :
    openSubfunctor A I = openSubfunctor A J ↔ I.radical = J.radical := by
  simp only [le_antisymm_iff, openSubfunctor_le_iff, Ideal.radical_le_radical_iff]

/-- Base change of `D(I)` along `ψ : A ⟶ A'` is `D(ψ_* I)`. -/
theorem preimage_openSubfunctor {A' : CommAlgCat.{u} R} (ψ : A ⟶ A') (I : Ideal A) :
    (openSubfunctor A I).preimage (yoneda.map ψ.op) = openSubfunctor A' (I.map ψ.hom) := by
  refine eq_iff_forall_op_mem.2 fun B φ ↦ ?_
  rw [op_mem_preimage_yoneda_map_op_iff, mem_openSubfunctor_iff, mem_openSubfunctor_iff,
    CommAlgCat.hom_comp, ← Ideal.map_mapₐ]

/-! ### Principal opens -/

variable (f : A)

/-- `D(f)` is the range of `h_{A[1/f]} ⟶ h_A`. -/
theorem openSubfunctor_span_singleton_eq_range :
    openSubfunctor A (Ideal.span {f}) =
      Subfunctor.range (yoneda.map (principalLocalizationMap A f).op) := by
  refine eq_iff_forall_op_mem.2 fun B φ ↦ ?_
  rw [mem_range_yoneda_map_op_iff, mem_openSubfunctor_span_singleton_iff]
  refine ⟨fun h ↦ ⟨awayLift f φ h, principalLocalizationMap_awayLift f φ h⟩, ?_⟩
  rintro ⟨ψ, rfl⟩
  exact isUnit_principalLocalizationMap_comp_apply f ψ

/-- The principal open `D(f)` is represented by `A[1/f]`. -/
noncomputable def openSubfunctorAwayIso :
    yoneda.obj (op (CommAlgCat.of R (Localization.Away f))) ≅
      (openSubfunctor A (Ideal.span {f})).toFunctor :=
  Subfunctor.isoOfRangeEq _ (openSubfunctor_span_singleton_eq_range f).symm

/-- The representation of `D(f)` by `A[1/f]` is compatible with the inclusions into `h_A`. -/
@[reassoc (attr := simp)]
theorem openSubfunctorAwayIso_hom_ι :
    (openSubfunctorAwayIso f).hom ≫ (openSubfunctor A (Ideal.span {f})).ι =
      yoneda.map (principalLocalizationMap A f).op :=
  Subfunctor.isoOfRangeEq_hom_ι _ _

variable {f}

/-- `D(f) ⊆ D(I)` for `f ∈ I`. -/
theorem openSubfunctor_span_singleton_le (hf : f ∈ I) :
    openSubfunctor A (Ideal.span {f}) ≤ openSubfunctor A I :=
  openSubfunctor_mono ((Ideal.span_singleton_le_iff_mem I).2 hf)

/-- For a point `φ` of `D(I)` there are finitely many `f ∈ I` whose images generate the unit
ideal of the test algebra. This is the algebraic input for covering `D(I)` by the principal opens
`D(f)`; the Zariski cover itself is `sieveOfSection_iSup_openSubfunctor_mem_zariskiTopology` in
`AffineSubfunctor/Zariski.lean`. -/
theorem exists_finset_of_mem_openSubfunctor {B : CommAlgCat.{u} R} {φ : A ⟶ B}
    (hφ : φ.op ∈ (openSubfunctor A I).obj (op (op B))) :
    ∃ s : Finset A, ↑s ⊆ (I : Set A) ∧ Ideal.span (φ.hom '' s) = ⊤ := by
  classical
  rw [mem_openSubfunctor_iff, Ideal.map] at hφ
  obtain ⟨T, hT, hT'⟩ := (Ideal.span_eq_top_iff_finite _).1 hφ
  obtain ⟨s, hs, rfl⟩ := Finset.subset_set_image_iff.1 hT
  exact ⟨s, hs, by rwa [Finset.coe_image] at hT'⟩

/-- After inverting `φ f`, a point `φ` of `h_A` lies in `D(f)`. -/
theorem comp_principalLocalizationMap_mem_openSubfunctor {B : CommAlgCat.{u} R} (φ : A ⟶ B) :
    (φ ≫ principalLocalizationMap B (φ.hom f)).op ∈
      (openSubfunctor A (Ideal.span {f})).obj (op (op (CommAlgCat.of R
        (Localization.Away (φ.hom f))))) := by
  rw [mem_openSubfunctor_span_singleton_iff, CommAlgCat.hom_comp, AlgHom.comp_apply]
  exact isUnit_principalLocalizationMap_comp_apply (φ.hom f) (𝟙 _)

end Open

/-! ### Checks on polynomial algebras -/

section Checks

variable (k : Type u) [CommRing k] [Nontrivial k]

omit [Nontrivial k] in
/-- On `k[x, y]`, the quotient point `k[x, y] ⟶ k[x, y] ⧸ (xy)` lies in `V(xy)`. -/
theorem quotientMk_mem_closedSubfunctor_xy :
    let A := of k (MvPolynomial (Fin 2) k)
    let xy : A := MvPolynomial.X 0 * MvPolynomial.X 1
    (quotientMk (Ideal.span {xy})).op ∈ (closedSubfunctor A (Ideal.span {xy})).obj _ :=
  quotientMk_mem_closedSubfunctor_iff.2 le_rfl

/-- On `k[x, y]`, the quotient point `k[x, y] ⟶ k[x, y] ⧸ (xy)` lies in neither `V(x)` nor
`V(y)`. -/
theorem quotientMk_notMem_sup_closedSubfunctor_x_y :
    let A := of k (MvPolynomial (Fin 2) k)
    let x : A := MvPolynomial.X 0
    let y : A := MvPolynomial.X 1
    (quotientMk (Ideal.span {x * y})).op ∉
      (closedSubfunctor A (Ideal.span {x}) ⊔ closedSubfunctor A (Ideal.span {y})).obj _ := by
  intro A x y h
  rw [Subfunctor.max_obj, Set.mem_union] at h
  rcases h with h | h <;> rw [mem_closedSubfunctor_span_singleton_iff, quotientMk_apply,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
  · exact MvPolynomial.X_dvd_X.not.2 (by decide) (dvd_trans (dvd_mul_left _ _) h)
  · exact MvPolynomial.X_dvd_X.not.2 (by decide) (dvd_trans (dvd_mul_right _ _) h)

/-- On `k[x, y]`, the presheaf union `V(x) ⊔ V(y)` is not a closed subfunctor. -/
theorem not_exists_closedSubfunctor_eq_sup_x_y :
    let A := of k (MvPolynomial (Fin 2) k)
    ¬ ∃ K, closedSubfunctor A K =
      closedSubfunctor A (Ideal.span {MvPolynomial.X 0}) ⊔
        closedSubfunctor A (Ideal.span {MvPolynomial.X 1}) := by
  intro A
  rw [exists_closedSubfunctor_eq_sup_iff]
  rintro (h | h) <;> rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton] at h <;>
    exact MvPolynomial.X_dvd_X.not.2 (by decide) h

omit [Nontrivial k] in
/-- On `k[x]`, `D(x) = D(x²)`: open subfunctors only see radicals. -/
theorem openSubfunctor_X_eq_X_sq :
    openSubfunctor (of k (Polynomial k)) (Ideal.span {(Polynomial.X : Polynomial k)}) =
      openSubfunctor (of k (Polynomial k)) (Ideal.span {(Polynomial.X ^ 2 : Polynomial k)}) := by
  rw [openSubfunctor_eq_iff, ← Ideal.span_singleton_pow, Ideal.radical_pow _ two_ne_zero]

/-- On `k[x]`, `V(x) ≠ V(x²)`: closed subfunctors see the ideal itself. -/
theorem closedSubfunctor_X_ne_X_sq :
    closedSubfunctor (of k (Polynomial k)) (Ideal.span {(Polynomial.X : Polynomial k)}) ≠
      closedSubfunctor (of k (Polynomial k)) (Ideal.span {(Polynomial.X ^ 2 : Polynomial k)}) := by
  rw [Ne, closedSubfunctor_inj]
  intro h
  have : (Polynomial.X : Polynomial k) ∈ Ideal.span {Polynomial.X ^ 2} :=
    h ▸ Ideal.mem_span_singleton_self _
  rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at this
  simpa using this 1 one_lt_two

end Checks

end TauCeti.FunctorOfPoints
