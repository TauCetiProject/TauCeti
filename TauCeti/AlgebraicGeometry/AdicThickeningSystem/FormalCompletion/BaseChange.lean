/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicThickeningSystem.InfinitesimalFiberSections
public import TauCeti.AlgebraicGeometry.AdicThickeningSystem.Pullback
public import TauCeti.AlgebraicGeometry.Fibers

/-!
# Base change of formal completions

Let `I` be an ideal sheaf on a base scheme `S`. In a fibre product `P = X ×_S T`, complete
each scheme along the inverse image of `I`. The resulting square is cartesian at each
infinitesimal level and is a pullback of adic thickening systems. The projections are the
restrictions of the original projections. In particular this applies to completed extension
of scalars for p-adic formal models.

For a scheme `X` over `Spec R` and an `R`-algebra `k` in which `J` vanishes,
`genericFiberToInfinitesimalFiber` pulls back the map from `Spec k` to `Spec (R/J^(n+1))`
along the projection of the infinitesimal fibre. These maps commute with the transitions
and are natural in `X`. For a local ring and `J` contained in its maximal ideal, taking
`k` to be the residue field gives closed immersions of the special fibre. For `J = (p)`
the first such immersion is the further reduction from the fibre over `R/p`.
-/

public section

open CategoryTheory Limits
open TauCeti.AlgebraicGeometry (AdicThickeningSystem)

universe u

namespace AlgebraicGeometry.Scheme.formalCompletion

open IdealSheafData

variable {P X T S : Scheme.{u}} {a : P ⟶ X} {b : P ⟶ T} {f : X ⟶ S} {g : T ⟶ S}
variable {IP : P.IdealSheafData} {IX : X.IdealSheafData} {IT : T.IdealSheafData}

/-- In a scheme fibre square over `S`, completing all four schemes along the inverse image of
an ideal sheaf on `S` gives a cartesian square at every infinitesimal level. -/
theorem isPullback_map_app_of_isPullback (sq : IsPullback a b f g) (I : S.IdealSheafData)
    (hX : I.comap f = IX) (hT : I.comap g = IT) (hP : IT.comap b = IP) (n : ℕ) :
    IsPullback
      ((map a (show IX.comap a ≤ IP by rw [← hX, ← comap_comp, sq.w, comap_comp, hT, hP])).app n)
      ((map b hP.le).app n) ((map f hX.le).app n) ((map g hT.le).app n) := by
  have ha : IX.comap a = IP := by rw [← hX, ← comap_comp, sq.w, comap_comp, hT, hP]
  -- Pull back over the uncompleted base first, then cancel the base square for `X`.
  have outer := ((isPullback_map_app b hP n).flip.paste_vert sq.flip).flip
  rw [← map_app_toScheme a ha.le n, ← map_app_toScheme g hT.le n] at outer
  refine outer.of_right ?_ (isPullback_map_app f hX n)
  have comm := (map_comp_eq (K := I) sq.w ha.le hX.le
    (by rw [comap_comp, hT, hP])).trans (map_comp b g hP.le hT.le).symm
  rw [← AdicThickeningSystem.comp_app, ← AdicThickeningSystem.comp_app, comm]

/-- In a scheme fibre square over `S`, completing all four schemes along the inverse image of
an ideal sheaf on `S` gives a pullback square of adic thickening systems, with the canonical
restriction maps as its projections. -/
theorem isPullback_map_of_isPullback (sq : IsPullback a b f g) (I : S.IdealSheafData)
    (hX : I.comap f = IX) (hT : I.comap g = IT) (hP : IT.comap b = IP) :
    IsPullback
      (map a (show IX.comap a ≤ IP by rw [← hX, ← comap_comp, sq.w, comap_comp, hT, hP]))
      (map b hP.le) (map f hX.le) (map g hT.le) := by
  let := isAdicHom_map g hT
  have h := isPullback_map_app_of_isPullback sq I hX hT hP
  have ha : IX.comap a = IP := by rw [← hX, ← comap_comp, sq.w, comap_comp, hT, hP]
  have comm : map a ha.le ≫ map f hX.le = map b hP.le ≫ map g hT.le := by
    apply AdicThickeningSystem.hom_ext
    intro n
    rw [AdicThickeningSystem.comp_app, AdicThickeningSystem.comp_app]
    exact (h n).w
  let lift := AdicThickeningSystem.pullback.lift _ _ comm
  have : IsIso lift := (AdicThickeningSystem.isIso_iff_forall_isIso_app lift).2 fun n ↦ by
    rw [AdicThickeningSystem.pullback.lift_app]
    exact (h n).isoPullback.isIso_hom
  let pb := AdicThickeningSystem.isPullback_pullback (map f hX.le) (map g hT.le)
  exact pb.of_iso' (asIso lift) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [lift]) (by simp [lift]) (by simp) (by simp)

end AlgebraicGeometry.Scheme.formalCompletion

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti TauCeti.AlgebraicGeometry.AdicThickeningSystem
open IdealSheafData formalCompletion

variable {R : Type u} [CommRing R] {X : Scheme.{u}}
variable (f : X ⟶ Spec (.of R)) (k : Type u) [CommRing k] [Algebra R k]
variable {J : Ideal R} (hJ : J ≤ RingHom.ker (algebraMap R k))

local notation "K" => comap (ofIdealSpec (R := CommRingCat.of R) J) f
local notation "𝔛" => X.formalCompletion K
local notation "ι" => genericFiberι R k f

/-- The map from the fibre over `k` to the `n`-th infinitesimal fibre along `J`, induced by the
factorization of the algebra map through `R/J^(n+1)`. -/
noncomputable def genericFiberToInfinitesimalFiber (n : ℕ) :
    (genericFiber R k f).left ⟶ (𝔛).X n :=
  (f.isPullback_infinitesimalFiberToSpec J n).lift ι
    ((genericFiber R k f).hom ≫ specAlgebraToInfinitesimalBase k hJ n)
    ((genericFiberι_toBase R k f).trans
      ((congrArg ((genericFiber R k f).hom ≫ ·)
        (specAlgebraToInfinitesimalBase_spfToSpec k hJ n).symm).trans (Category.assoc _ _ _).symm))

/-- The morphism from the fibre over `k` to an infinitesimal fibre preserves the
projection to the original scheme. -/
@[reassoc (attr := simp)]
theorem genericFiberToInfinitesimalFiber_toScheme (n : ℕ) :
    f.genericFiberToInfinitesimalFiber k hJ n ≫ toScheme X K n = ι :=
  (f.isPullback_infinitesimalFiberToSpec J n).lift_fst _ _ _

/-- The fibre over `k` is the pullback of each infinitesimal fibre along the map from `Spec k`
to the corresponding infinitesimal neighbourhood of the base. -/
theorem isPullback_genericFiberToInfinitesimalFiber (n : ℕ) :
    IsPullback (f.genericFiberToInfinitesimalFiber k hJ n) (genericFiber R k f).hom
      ((f.infinitesimalFiberToSpec J).app n) (specAlgebraToInfinitesimalBase k hJ n) := by
  have outer := isPullback_genericFiber R k f
  rw [← specAlgebraToInfinitesimalBase_spfToSpec k hJ n] at outer
  exact outer.of_right' (f.isPullback_infinitesimalFiberToSpec J n)

/-- If the algebra map is surjective, the fibre over `k` is a closed subscheme of each
infinitesimal fibre. -/
theorem isClosedImmersion_genericFiberToInfinitesimalFiber
    (hs : Function.Surjective (algebraMap R k)) (n : ℕ) :
    IsClosedImmersion (f.genericFiberToInfinitesimalFiber k hJ n) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (f.isPullback_genericFiberToInfinitesimalFiber k hJ n).flip
    (isClosedImmersion_specAlgebraToInfinitesimalBase k hJ hs n)

/-- The morphism from the fibre over `k` respects the projection to the infinitesimal
neighbourhood of the base. -/
@[reassoc (attr := simp)]
theorem genericFiberToInfinitesimalFiber_infinitesimalFiberToSpec (n : ℕ) :
    f.genericFiberToInfinitesimalFiber k hJ n ≫ (f.infinitesimalFiberToSpec J).app n =
      (genericFiber R k f).hom ≫ specAlgebraToInfinitesimalBase k hJ n :=
  (f.isPullback_genericFiberToInfinitesimalFiber k hJ n).w

/-- The maps from the fibre over `k` agree under the transition to the next infinitesimal
neighbourhood. -/
@[reassoc (attr := simp)]
theorem genericFiberToInfinitesimalFiber_ι (n : ℕ) :
    f.genericFiberToInfinitesimalFiber k hJ n ≫ (𝔛).ι n =
      f.genericFiberToInfinitesimalFiber k hJ (n + 1) := by
  apply (cancel_mono (toScheme X K (n + 1))).mp
  rw [Category.assoc, ι_toScheme, genericFiberToInfinitesimalFiber_toScheme,
    genericFiberToInfinitesimalFiber_toScheme]

/-- The maps from the fibres over `k` to the infinitesimal fibres are natural in
morphisms of schemes over the base ring. -/
@[reassoc]
theorem genericFiberToInfinitesimalFiber_naturality {Y : Scheme.{u}}
    {f' : Y ⟶ Spec (.of R)} (v : X ⟶ Y) (hv : v ≫ f' = f) (n : ℕ) :
    genericFiberMapOfHom R k v hv ≫ f'.genericFiberToInfinitesimalFiber k hJ n =
      f.genericFiberToInfinitesimalFiber k hJ n ≫
        (map (I := K) (J := (ofIdealSpec (R := CommRingCat.of R) J).comap f') v
          (by rw [← comap_comp, hv])).app n := by
  apply (cancel_mono (toScheme Y ((ofIdealSpec (R := CommRingCat.of R) J).comap f') n)).mp
  rw [Category.assoc, Category.assoc, genericFiberToInfinitesimalFiber_toScheme,
    map_app_toScheme, genericFiberToInfinitesimalFiber_toScheme_assoc]
  exact genericFiberMapOfHom_genericFiberι R k v hv

end AlgebraicGeometry.Scheme.Hom
