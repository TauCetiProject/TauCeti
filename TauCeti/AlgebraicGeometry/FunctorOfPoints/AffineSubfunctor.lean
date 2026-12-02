/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.CategoryTheory.Subfunctor.Image
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.Away.Basic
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
* `exists_finset_of_mem_openSubfunctor`: a point of `D(I)` is covered by finitely many
  principal opens `D(f)` with `f ∈ I`, after localizing its test algebra.
* Lattice laws: `closedSubfunctor_sup`, `closedSubfunctor_sup_le`, `closedSubfunctor_inf_le_iff`,
  `openSubfunctor_mul`, `openSubfunctor_top`, `mem_closedSubfunctor_top_iff`.
* `openSubfunctor_eq_iff`: `D(I) = D(J)` if and only if `I.radical = J.radical`, while
  `closedSubfunctor_eq_iff`: `V(I) = V(J)` if and only if `I = J`.
* `closedSubfunctor_preimage`, `openSubfunctor_preimage`: base change along `ψ : A ⟶ A'`.
* `exists_closedSubfunctor_eq_sup_iff`: the presheaf union `V(I) ⊔ V(J)` is closed only when
  `I` and `J` are comparable.
* Checks on `k[x, y]` and `k[x]`: `quotientMap_mem_closedSubfunctor_xy`,
  `not_exists_closedSubfunctor_eq_sup_xy`, `openSubfunctor_X_eq_X_sq`,
  `closedSubfunctor_X_ne_X_sq`.

The statements involving the algebraic Zariski topology (the Zariski-sheaf union of `D(I)` and
`D(J)` is `D(I ⊔ J)`, and `D(2, x) ⊆ h_{ℤ[x]}` is not representable) are not treated here.

## References

* N. P. Strickland, *Formal schemes and formal groups*, §2.3, arXiv:math/0011121.
-/

@[expose] public section

open CategoryTheory Opposite

universe u v w

namespace CategoryTheory.Subfunctor

variable {C : Type u} [Category.{v} C] {F F' : C ⥤ Type w}

/-- A subfunctor which is the range of a monomorphism is isomorphic to its source. -/
noncomputable def isoOfRangeEq (p : F' ⟶ F) [Mono p] {G : Subfunctor F} (h : range p = G) :
    F' ≅ G.toFunctor := by
  subst h
  exact asIso (toRange p)

@[reassoc (attr := simp)]
theorem isoOfRangeEq_hom_ι (p : F' ⟶ F) [Mono p] {G : Subfunctor F} (h : range p = G) :
    (isoOfRangeEq p h).hom ≫ G.ι = p := by
  subst h
  rfl

end CategoryTheory.Subfunctor

namespace TauCeti.FunctorOfPoints

variable {R : Type u} [CommRing R]

section Points

variable {A : CommAlgCat.{u} R}

/-- Subfunctors of `h_A` are compared on their algebra-valued points. -/
theorem subfunctor_le_iff {G G' : Subfunctor (yoneda.obj (op A))} :
    G ≤ G' ↔ ∀ (B : CommAlgCat.{u} R) (φ : A ⟶ B),
      φ.op ∈ G.obj (op (op B)) → φ.op ∈ G'.obj (op (op B)) :=
  ⟨fun h _ _ hφ ↦ h _ hφ, fun h B φ hφ ↦ h B.unop.unop φ.unop hφ⟩

/-- Subfunctors of `h_A` are equal when they have the same algebra-valued points. -/
theorem subfunctor_eq_iff {G G' : Subfunctor (yoneda.obj (op A))} :
    G = G' ↔ ∀ (B : CommAlgCat.{u} R) (φ : A ⟶ B),
      φ.op ∈ G.obj (op (op B)) ↔ φ.op ∈ G'.obj (op (op B)) := by
  simp only [le_antisymm_iff, subfunctor_le_iff]
  exact ⟨fun h B φ ↦ ⟨h.1 B φ, h.2 B φ⟩, fun h ↦ ⟨fun B φ ↦ (h B φ).1, fun B φ ↦ (h B φ).2⟩⟩

/-- A point of `h_A` lies in the range of `yoneda.map q.op` exactly when it factors through
`q`. -/
theorem mem_range_yoneda_map_op_iff {A' : CommAlgCat.{u} R} (q : A ⟶ A')
    {B : CommAlgCat.{u} R} (φ : A ⟶ B) :
    φ.op ∈ (Subfunctor.range (yoneda.map q.op)).obj (op (op B)) ↔ ∃ ψ : A' ⟶ B, q ≫ ψ = φ := by
  refine ⟨fun ⟨ψ, hψ⟩ ↦ ⟨ψ.unop, Quiver.Hom.op_inj hψ⟩, fun ⟨ψ, hψ⟩ ↦ ⟨ψ.op, ?_⟩⟩
  simp [← hψ]

end Points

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

theorem mem_closedSubfunctor_iff {B : CommAlgCat.{u} R} (φ : A ⟶ B) :
    φ.op ∈ (closedSubfunctor A I).obj (op (op B)) ↔ ∀ a ∈ I, φ.hom a = 0 :=
  Iff.rfl

theorem mem_closedSubfunctor_iff_le_ker {B : CommAlgCat.{u} R} (φ : A ⟶ B) :
    φ.op ∈ (closedSubfunctor A I).obj (op (op B)) ↔ I ≤ RingHom.ker φ.hom :=
  Iff.rfl

/-- The quotient map `A ⟶ A ⧸ I`. -/
abbrev quotientMap (I : Ideal A) : A ⟶ CommAlgCat.of R (A ⧸ I) :=
  CommAlgCat.ofHom (Ideal.Quotient.mkₐ R I)

instance (I : Ideal A) : Epi (quotientMap I) :=
  ⟨fun _ _ h ↦ CommAlgCat.hom_ext (Ideal.Quotient.algHom_ext R (congrArg CommAlgCat.Hom.hom h))⟩

/-- The quotient point `A ⟶ A ⧸ K` lies in `V(I)` exactly when `I ≤ K`. -/
theorem quotientMap_mem_closedSubfunctor_iff {K : Ideal A} :
    (quotientMap K).op ∈ (closedSubfunctor A I).obj (op (op (CommAlgCat.of R (A ⧸ K)))) ↔
      I ≤ K := by
  rw [mem_closedSubfunctor_iff_le_ker]
  exact Iff.of_eq (congrArg (I ≤ ·) (Ideal.Quotient.mkₐ_ker R K))

theorem closedSubfunctor_eq_range :
    closedSubfunctor A I = Subfunctor.range (yoneda.map (quotientMap I).op) := by
  refine subfunctor_eq_iff.2 fun B φ ↦ ?_
  rw [mem_range_yoneda_map_op_iff, mem_closedSubfunctor_iff]
  refine ⟨fun h ↦ ⟨CommAlgCat.ofHom (Ideal.Quotient.liftₐ I φ.hom h), ?_⟩, ?_⟩
  · ext a
    rfl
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
      yoneda.map (quotientMap I).op :=
  Subfunctor.isoOfRangeEq_hom_ι _ _

theorem closedSubfunctor_antitone {I J : Ideal A} (h : I ≤ J) :
    closedSubfunctor A J ≤ closedSubfunctor A I :=
  subfunctor_le_iff.2 fun _ _ hφ a ha ↦ hφ a (h ha)

theorem closedSubfunctor_le_iff {I J : Ideal A} :
    closedSubfunctor A I ≤ closedSubfunctor A J ↔ J ≤ I := by
  refine ⟨fun h ↦ ?_, closedSubfunctor_antitone⟩
  rw [← quotientMap_mem_closedSubfunctor_iff]
  exact subfunctor_le_iff.1 h _ _ (quotientMap_mem_closedSubfunctor_iff.2 le_rfl)

/-- Closed subfunctors of `h_A` determine their ideals. -/
theorem closedSubfunctor_eq_iff {I J : Ideal A} :
    closedSubfunctor A I = closedSubfunctor A J ↔ I = J := by
  simp only [le_antisymm_iff, closedSubfunctor_le_iff]
  exact and_comm

theorem closedSubfunctor_injective : Function.Injective (closedSubfunctor A) :=
  fun _ _ h ↦ closedSubfunctor_eq_iff.1 h

/-- `V(I) ⊓ V(J) = V(I ⊔ J)`. -/
theorem closedSubfunctor_sup (I J : Ideal A) :
    closedSubfunctor A (I ⊔ J) = closedSubfunctor A I ⊓ closedSubfunctor A J := by
  refine subfunctor_eq_iff.2 fun B φ ↦ ?_
  exact sup_le_iff (a := I) (b := J) (c := RingHom.ker φ.hom)

@[simp]
theorem closedSubfunctor_bot : closedSubfunctor A ⊥ = ⊤ :=
  subfunctor_eq_iff.2 fun B φ ↦ iff_true_intro fun a ha ↦ by
    rw [(Submodule.mem_bot A).1 ha, map_zero]

/-- `V(⊤)` is empty on nonzero test algebras. -/
theorem mem_closedSubfunctor_top_iff {B : CommAlgCat.{u} R} (φ : A ⟶ B) :
    φ.op ∈ (closedSubfunctor A ⊤).obj (op (op B)) ↔ Subsingleton B := by
  rw [mem_closedSubfunctor_iff_le_ker, top_le_iff, Ideal.eq_top_iff_one, RingHom.mem_ker,
    map_one, eq_comm, subsingleton_iff_zero_eq_one]

/-- The presheaf union `V(I) ⊔ V(J)` is contained in `V(I ⊓ J)`. -/
theorem closedSubfunctor_sup_le (I J : Ideal A) :
    closedSubfunctor A I ⊔ closedSubfunctor A J ≤ closedSubfunctor A (I ⊓ J) :=
  sup_le (closedSubfunctor_antitone inf_le_left) (closedSubfunctor_antitone inf_le_right)

/-- `V(I ⊓ J) ⊆ V(I * J)`. -/
theorem closedSubfunctor_inf_le_mul (I J : Ideal A) :
    closedSubfunctor A (I ⊓ J) ≤ closedSubfunctor A (I * J) :=
  closedSubfunctor_antitone Ideal.mul_le_inf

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
    have hmem := subfunctor_le_iff.1 (hK ▸ hle) _ _
      (quotientMap_mem_closedSubfunctor_iff (I := I ⊓ J) (K := I ⊓ J) |>.2 le_rfl)
    rcases hmem with h | h
    · exact .inl (le_inf_iff.1 (quotientMap_mem_closedSubfunctor_iff.1 h)).2
    · exact .inr (le_inf_iff.1 (quotientMap_mem_closedSubfunctor_iff.1 h)).1
  · rintro (h | h)
    · exact ⟨I, (sup_eq_left.2 (closedSubfunctor_antitone h)).symm⟩
    · exact ⟨J, (sup_eq_right.2 (closedSubfunctor_antitone h)).symm⟩

/-- Base change of `V(I)` along `ψ : A ⟶ A'` is `V(ψ_* I)`. -/
theorem closedSubfunctor_preimage {A' : CommAlgCat.{u} R} (ψ : A ⟶ A') (I : Ideal A) :
    (closedSubfunctor A I).preimage (yoneda.map ψ.op) =
      closedSubfunctor A' (I.map ψ.hom) := by
  refine subfunctor_eq_iff.2 fun B φ ↦ ?_
  simp only [Subfunctor.preimage_obj, Set.mem_preimage, mem_closedSubfunctor_iff_le_ker,
    Ideal.map_le_iff_le_comap]
  exact Iff.rfl

end Closed

/-! ### The open subfunctor `D(I)` -/

/-- Extension of ideals along a composite of algebra maps. -/
theorem map_hom_comp {A B C : CommAlgCat.{u} R} (I : Ideal A) (φ : A ⟶ B) (ψ : B ⟶ C) :
    I.map (φ ≫ ψ).hom = (I.map φ.hom).map ψ.hom :=
  (Ideal.map_map (φ.hom : A →+* B) (ψ.hom : B →+* C)).symm

section Open

variable (A : CommAlgCat.{u} R) (I : Ideal A)

/-- The open subfunctor `D(I) ⊆ h_A`, whose `B`-points are the algebra maps `A ⟶ B` sending
`I` onto the unit ideal of `B`. -/
def openSubfunctor : Subfunctor (yoneda.obj (op A)) where
  obj B := {φ | I.map φ.unop.hom = ⊤}
  map {B C} i φ hφ := by
    change I.map (φ.unop ≫ i.unop.unop).hom = ⊤
    rw [map_hom_comp, show I.map φ.unop.hom = ⊤ from hφ, Ideal.map_top]

variable {A I}

theorem mem_openSubfunctor_iff {B : CommAlgCat.{u} R} (φ : A ⟶ B) :
    φ.op ∈ (openSubfunctor A I).obj (op (op B)) ↔ I.map φ.hom = ⊤ :=
  Iff.rfl

theorem openSubfunctor_mono {I J : Ideal A} (h : I ≤ J) :
    openSubfunctor A I ≤ openSubfunctor A J :=
  subfunctor_le_iff.2 fun _ φ hφ ↦ top_le_iff.1 <|
    (show I.map φ.hom = ⊤ from hφ).ge.trans (Ideal.map_mono h)

/-- `D(f)` consists of the points sending `f` to a unit. -/
theorem mem_openSubfunctor_span_singleton_iff {f : A} {B : CommAlgCat.{u} R} (φ : A ⟶ B) :
    φ.op ∈ (openSubfunctor A (Ideal.span {f})).obj (op (op B)) ↔ IsUnit (φ.hom f) := by
  rw [mem_openSubfunctor_iff, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top]

@[simp]
theorem openSubfunctor_top : openSubfunctor A ⊤ = ⊤ :=
  subfunctor_eq_iff.2 fun _ φ ↦ iff_true_intro (Ideal.map_top φ.hom)

/-- `D(I) ⊓ D(J) = D(I * J)`. -/
theorem openSubfunctor_mul (I J : Ideal A) :
    openSubfunctor A (I * J) = openSubfunctor A I ⊓ openSubfunctor A J := by
  refine subfunctor_eq_iff.2 fun B φ ↦ ?_
  change (I * J).map φ.hom = ⊤ ↔ I.map φ.hom = ⊤ ∧ J.map φ.hom = ⊤
  rw [Ideal.map_mul]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂, Ideal.top_mul]⟩
  · exact top_le_iff.1 (h.ge.trans Ideal.mul_le_left)
  · exact top_le_iff.1 (h.ge.trans Ideal.mul_le_right)

/-- `D(I) ⊔ D(J) ⊆ D(I ⊔ J)` as presheaves. -/
theorem openSubfunctor_sup_le (I J : Ideal A) :
    openSubfunctor A I ⊔ openSubfunctor A J ≤ openSubfunctor A (I ⊔ J) :=
  sup_le (openSubfunctor_mono le_sup_left) (openSubfunctor_mono le_sup_right)

/-- `D(I) ⊆ D(J)` if and only if `I ⊆ √J`. -/
theorem openSubfunctor_le_iff {I J : Ideal A} :
    openSubfunctor A I ≤ openSubfunctor A J ↔ I ≤ J.radical := by
  constructor
  · intro h
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨hJP, hP⟩ f hf ↦ ?_
    by_contra hfP
    let φ : A ⟶ CommAlgCat.of R (Localization.AtPrime P) :=
      CommAlgCat.ofHom (IsScalarTower.toAlgHom R A (Localization.AtPrime P))
    have hI : φ.op ∈ (openSubfunctor A I).obj (op (op (CommAlgCat.of R _))) := by
      rw [mem_openSubfunctor_iff, Ideal.eq_top_iff_one]
      obtain ⟨u, hu⟩ := (IsLocalization.AtPrime.isUnit_to_map_iff
        (Localization.AtPrime P) P f).2 hfP
      have : (u⁻¹ : (Localization.AtPrime P)ˣ) * φ.hom f ∈ I.map φ.hom :=
        Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hf)
      rwa [show φ.hom f = u from hu.symm, Units.inv_mul] at this
    have hJ := subfunctor_le_iff.1 h _ _ hI
    rw [mem_openSubfunctor_iff] at hJ
    refine (IsLocalRing.maximalIdeal.isMaximal (Localization.AtPrime P)).ne_top (top_le_iff.1 ?_)
    rw [← hJ, ← IsLocalization.AtPrime.map_eq_maximalIdeal P (Localization.AtPrime P)]
    exact Ideal.map_mono hJP
  · intro h
    refine subfunctor_le_iff.2 fun B φ (hφ : I.map φ.hom = ⊤) ↦ ?_
    rw [mem_openSubfunctor_iff]
    by_contra hne
    obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal _ hne
    have hJ : J.radical ≤ M.comap φ.hom :=
      (Ideal.IsPrime.radical_le_iff (hM.isPrime.comap φ.hom)).2
        (Ideal.map_le_iff_le_comap.1 hJM)
    exact hM.ne_top (top_le_iff.1 (hφ ▸ Ideal.map_le_iff_le_comap.2 (h.trans hJ)))

/-- Open subfunctors of `h_A` see exactly the radicals of their ideals. -/
theorem openSubfunctor_eq_iff {I J : Ideal A} :
    openSubfunctor A I = openSubfunctor A J ↔ I.radical = J.radical := by
  simp only [le_antisymm_iff, openSubfunctor_le_iff, Ideal.radical_le_radical_iff]

/-- Base change of `D(I)` along `ψ : A ⟶ A'` is `D(ψ_* I)`. -/
theorem openSubfunctor_preimage {A' : CommAlgCat.{u} R} (ψ : A ⟶ A') (I : Ideal A) :
    (openSubfunctor A I).preimage (yoneda.map ψ.op) = openSubfunctor A' (I.map ψ.hom) := by
  refine subfunctor_eq_iff.2 fun B φ ↦ ?_
  change I.map (ψ ≫ φ).hom = ⊤ ↔ (I.map ψ.hom).map φ.hom = ⊤
  rw [map_hom_comp]

/-! ### Principal opens -/

variable (f : A)

/-- The localization map `A ⟶ A[1/f]`. -/
noncomputable abbrev awayMap : A ⟶ CommAlgCat.of R (Localization.Away f) :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom R A (Localization.Away f))

instance : Epi (awayMap f) :=
  ⟨fun _ _ h ↦ CommAlgCat.hom_ext <| AlgHom.toRingHom_injective <|
    IsLocalization.ringHom_ext (Submonoid.powers f) <| RingHom.ext fun a ↦ by
      simpa using DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom h) a⟩

/-- The `R`-algebra map `A[1/f] ⟶ B` extending a point sending `f` to a unit. -/
noncomputable def awayLift {B : CommAlgCat.{u} R} (φ : A ⟶ B) (hf : IsUnit (φ.hom f)) :
    CommAlgCat.of R (Localization.Away f) ⟶ B :=
  CommAlgCat.ofHom
    { IsLocalization.Away.lift f (g := φ.hom.toRingHom) hf with
      commutes' r := by
        simp [IsScalarTower.algebraMap_apply R A (Localization.Away f)] }

@[reassoc (attr := simp)]
theorem awayMap_awayLift {B : CommAlgCat.{u} R} (φ : A ⟶ B) (hf : IsUnit (φ.hom f)) :
    awayMap f ≫ awayLift f φ hf = φ := by
  ext a
  simp [awayLift]

theorem openSubfunctor_span_singleton_eq_range :
    openSubfunctor A (Ideal.span {f}) = Subfunctor.range (yoneda.map (awayMap f).op) := by
  refine subfunctor_eq_iff.2 fun B φ ↦ ?_
  rw [mem_range_yoneda_map_op_iff, mem_openSubfunctor_span_singleton_iff]
  refine ⟨fun h ↦ ⟨awayLift f φ h, awayMap_awayLift f φ h⟩, ?_⟩
  rintro ⟨ψ, rfl⟩
  exact (IsLocalization.Away.algebraMap_isUnit f).map ψ.hom

/-- The principal open `D(f)` is represented by `A[1/f]`. -/
noncomputable def openSubfunctorAwayIso :
    yoneda.obj (op (CommAlgCat.of R (Localization.Away f))) ≅
      (openSubfunctor A (Ideal.span {f})).toFunctor :=
  Subfunctor.isoOfRangeEq _ (openSubfunctor_span_singleton_eq_range f).symm

/-- The representation of `D(f)` by `A[1/f]` is compatible with the inclusions into `h_A`. -/
@[reassoc (attr := simp)]
theorem openSubfunctorAwayIso_hom_ι :
    (openSubfunctorAwayIso f).hom ≫ (openSubfunctor A (Ideal.span {f})).ι =
      yoneda.map (awayMap f).op :=
  Subfunctor.isoOfRangeEq_hom_ι _ _

variable {f}

theorem openSubfunctor_span_singleton_le (hf : f ∈ I) :
    openSubfunctor A (Ideal.span {f}) ≤ openSubfunctor A I :=
  openSubfunctor_mono ((Ideal.span_singleton_le_iff_mem I).2 hf)

/-- A point `φ` of `D(I)` is covered by finitely many principal opens: there are finitely many
`f ∈ I` whose images generate the unit ideal of the test algebra, and after inverting `φ f` the
point lies in `D(f)` (`comp_awayMap_mem_openSubfunctor`). -/
theorem exists_finset_of_mem_openSubfunctor {B : CommAlgCat.{u} R} {φ : A ⟶ B}
    (hφ : φ.op ∈ (openSubfunctor A I).obj (op (op B))) :
    ∃ s : Finset A, ↑s ⊆ (I : Set A) ∧ Ideal.span (φ.hom '' s) = ⊤ := by
  classical
  rw [mem_openSubfunctor_iff, Ideal.map, Ideal.eq_top_iff_one] at hφ
  obtain ⟨T, hT, h1⟩ := Submodule.mem_span_finite_of_mem_span hφ
  obtain ⟨s, hs, rfl⟩ := Finset.subset_set_image_iff.1 hT
  exact ⟨s, hs, (Ideal.eq_top_iff_one _).2 (by simpa using h1)⟩

/-- After inverting `φ f`, a point `φ` of `h_A` lies in `D(f)`. -/
theorem comp_awayMap_mem_openSubfunctor {B : CommAlgCat.{u} R} (φ : A ⟶ B) :
    (φ ≫ awayMap (φ.hom f)).op ∈
      (openSubfunctor A (Ideal.span {f})).obj (op (op (CommAlgCat.of R
        (Localization.Away (φ.hom f))))) := by
  rw [mem_openSubfunctor_span_singleton_iff]
  exact IsLocalization.Away.algebraMap_isUnit (φ.hom f)

end Open

/-! ### Checks on polynomial algebras -/

section Checks

variable (k : Type u) [CommRing k] [Nontrivial k]

/-- The plane `k[x, y]` as an object of `CommAlgCat k`. -/
noncomputable abbrev plane : CommAlgCat.{u} k := CommAlgCat.of k (MvPolynomial (Fin 2) k)

private theorem X_not_mem_span_singleton (i j : Fin 2) (hij : i ≠ j) (p : MvPolynomial (Fin 2) k) :
    (MvPolynomial.X i : MvPolynomial (Fin 2) k) ∉ Ideal.span {MvPolynomial.X j * p} := by
  rw [Ideal.mem_span_singleton]
  rintro ⟨c, hc⟩
  have := congrArg (MvPolynomial.eval (Pi.single i 1)) hc
  simp [hij.symm] at this

/-- On `k[x, y]`, the quotient point `k[x, y] ⟶ k[x, y] ⧸ (xy)` lies in `V(xy)` but in neither
`V(x)` nor `V(y)`. -/
theorem quotientMap_mem_closedSubfunctor_xy :
    let x : plane k := MvPolynomial.X 0
    let y : plane k := MvPolynomial.X 1
    (quotientMap (Ideal.span {x * y})).op ∈ (closedSubfunctor _ (Ideal.span {x * y})).obj _ ∧
      (quotientMap (Ideal.span {x * y})).op ∉
        (closedSubfunctor _ (Ideal.span {x}) ⊔ closedSubfunctor _ (Ideal.span {y})).obj _ := by
  intro x y
  refine ⟨quotientMap_mem_closedSubfunctor_iff.2 le_rfl, ?_⟩
  rintro (h | h) <;>
    rw [quotientMap_mem_closedSubfunctor_iff, Ideal.span_singleton_le_iff_mem] at h
  · exact X_not_mem_span_singleton k 0 1 (by decide) _ (by rwa [mul_comm] at h)
  · exact X_not_mem_span_singleton k 1 0 (by decide) _ h

/-- On `k[x, y]`, the presheaf union `V(x) ⊔ V(y)` is not a closed subfunctor. -/
theorem not_exists_closedSubfunctor_eq_sup_xy :
    ¬ ∃ K, closedSubfunctor (plane k) K =
      closedSubfunctor (plane k) (Ideal.span {MvPolynomial.X 0}) ⊔
        closedSubfunctor (plane k) (Ideal.span {MvPolynomial.X 1}) := by
  rw [exists_closedSubfunctor_eq_sup_iff]
  rintro (h | h) <;> rw [Ideal.span_singleton_le_iff_mem] at h
  · exact X_not_mem_span_singleton k 0 1 (by decide) 1 (by rwa [mul_one])
  · exact X_not_mem_span_singleton k 1 0 (by decide) 1 (by rwa [mul_one])

/-- The line `k[x]` as an object of `CommAlgCat k`. -/
noncomputable abbrev line : CommAlgCat.{u} k := CommAlgCat.of k (Polynomial k)

omit [Nontrivial k] in
/-- On `k[x]`, `D(x) = D(x²)`: open subfunctors only see radicals. -/
theorem openSubfunctor_X_eq_X_sq :
    openSubfunctor (line k) (Ideal.span {(Polynomial.X : line k)}) =
      openSubfunctor _ (Ideal.span {(Polynomial.X ^ 2 : line k)}) := by
  rw [openSubfunctor_eq_iff, ← Ideal.span_singleton_pow, Ideal.radical_pow _ two_ne_zero]

/-- On `k[x]`, `V(x) ≠ V(x²)`: closed subfunctors see the ideal itself. -/
theorem closedSubfunctor_X_ne_X_sq :
    closedSubfunctor (line k) (Ideal.span {(Polynomial.X : line k)}) ≠
      closedSubfunctor _ (Ideal.span {(Polynomial.X ^ 2 : line k)}) := by
  rw [Ne, closedSubfunctor_eq_iff]
  intro h
  have : (Polynomial.X : Polynomial k) ∈ Ideal.span {Polynomial.X ^ 2} :=
    h ▸ Ideal.mem_span_singleton_self _
  rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at this
  simpa using this 1 one_lt_two

end Checks

end TauCeti.FunctorOfPoints
