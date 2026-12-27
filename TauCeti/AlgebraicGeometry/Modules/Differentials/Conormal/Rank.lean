/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Conormal.Tower
public import TauCeti.AlgebraicGeometry.NormalCone.Regular.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import TauCeti.AlgebraicGeometry.Modules.Differentials.Cotangent.Sequence
import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
import TauCeti.AlgebraicGeometry.VectorBundle.ShortExact

/-!
# Ranks in the conormal sequence of a smooth tower

Let `i : X ⟶ P` and `j : X ⟶ Q` be immersions over `Spec R`, with ideals `I` and `J`, and let
`p : Q ⟶ P` be a smooth morphism with `j ≫ p = i`. If `P` and `Q` are smooth over `Spec R` of
relative dimensions `n` and `n + r`, then `i^* Ω_{P/R}` and `j^* Ω_{Q/P}` are vector bundles of
ranks `n` and `r`. If moreover `I/I²` is a vector bundle of rank `c`, for instance if `i` is a
regular immersion of codimension `c`, then `J/J²` is a vector bundle of rank `c + r`, by the short
exact sequence `0 ⟶ I/I² ⟶ J/J² ⟶ j^* Ω_{Q/P} ⟶ 0`.

This file proves these facts and bundles the three sheaves as finite locally free sheaves of fixed
rank.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.conormalBundle`, `AlgebraicGeometry.Scheme.Hom.differentialsBundle`
  and `AlgebraicGeometry.Scheme.Hom.cotangentCokernelBundle`: the sheaves `I/I²`,
  `i^* Ω_{P/R}` and `j^* Ω_{Q/P}` as finite locally free sheaves of fixed rank.
* `AlgebraicGeometry.Scheme.Hom.isVectorBundleOfRank_conormal_of_comp_eq`: the rank of the
  conormal sheaf in a smooth tower.
* `AlgebraicGeometry.Scheme.Hom.IsRegularImmersion.isVectorBundleOfRank_conormal`: the rank of
  the conormal sheaf of a regular immersion.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
open AlgebraicGeometry.Scheme.Modules (isVectorBundleOfRank isVectorBundleOfRank_iff)

universe u

namespace AlgebraicGeometry.Scheme.Hom

noncomputable section

variable {X P Q : Scheme.{u}}

/-- The conormal sheaf of a regular immersion of codimension `c` is a vector bundle of rank `c`. -/
theorem IsRegularImmersion.isVectorBundleOfRank_conormal {i : X ⟶ P} [IsImmersion i] {c : ℕ}
    (h : i.IsRegularImmersion c) : isVectorBundleOfRank X c i.conormalModule := by
  have h' := h.conormal.isVectorBundleOfRank_obj_obj
  rwa [h.conormal_obj_obj] at h'

/-! The bundled sheaves below have exposed bodies, so that morphisms of the underlying modules can
be used as morphisms of the bundled sheaves. -/

/-- The conormal sheaf of an immersion as a finite locally free sheaf of fixed rank. -/
@[expose]
def conormalBundle (i : X ⟶ P) [IsImmersion i] {c : ℕ}
    (h : isVectorBundleOfRank X c i.conormalModule) : FixedRank X c :=
  have h := isVectorBundleOfRank_iff.mp h
  ⟨⟨i.conormalModule, h.choose⟩, h.choose_spec⟩

/-- The module underlying `conormalBundle` is the conormal sheaf. -/
@[simp]
theorem conormalBundle_obj_obj (i : X ⟶ P) [IsImmersion i] {c : ℕ}
    (h : isVectorBundleOfRank X c i.conormalModule) :
    (i.conormalBundle h).obj.obj = i.conormalModule :=
  rfl

variable (R : Type u) [CommRing R] [P.Over (Spec (.of R))]

/-- The pullback of `Ω_{P/R}` to `X`, for `P` smooth over `Spec R` of relative dimension `n`, is a
vector bundle of rank `n`. -/
theorem isVectorBundleOfRank_pullback_relativeDifferentials (i : X ⟶ P) (n : ℕ)
    [SmoothOfRelativeDimension n (P ↘ Spec (.of R))] :
    isVectorBundleOfRank X n
      ((Scheme.Modules.pullback i).obj (P.relativeDifferentials R)) := by
  rw [← FixedRank.relativeDifferentials_obj_obj R P n]
  exact Scheme.Modules.isVectorBundleOfRank_pullback i
    (FixedRank.relativeDifferentials R P n).isVectorBundleOfRank_obj_obj

/-- The pullback of `Ω_{P/R}` to `X`, for `P` smooth over `Spec R` of relative dimension `n`, as a
finite locally free sheaf of rank `n`. -/
@[expose]
def differentialsBundle (i : X ⟶ P) (n : ℕ) [SmoothOfRelativeDimension n (P ↘ Spec (.of R))] :
    FixedRank X n :=
  have h := isVectorBundleOfRank_iff.mp
    (isVectorBundleOfRank_pullback_relativeDifferentials R i n)
  ⟨⟨(Scheme.Modules.pullback i).obj (P.relativeDifferentials R), h.choose⟩, h.choose_spec⟩

/-- The module underlying `differentialsBundle` is the pullback of `Ω_{P/R}`. -/
@[simp]
theorem differentialsBundle_obj_obj (i : X ⟶ P) (n : ℕ)
    [SmoothOfRelativeDimension n (P ↘ Spec (.of R))] :
    (i.differentialsBundle R n).obj.obj =
      (Scheme.Modules.pullback i).obj (P.relativeDifferentials R) :=
  rfl

variable [Q.Over (Spec (.of R))] {p : Q ⟶ P} [p.IsOver (Spec (.of R))] [Smooth p] {n r m : ℕ}
  [SmoothOfRelativeDimension n (P ↘ Spec (.of R))] [SmoothOfRelativeDimension m (Q ↘ Spec (.of R))]

variable (p) in
/-- Let `p : Q ⟶ P` be a smooth morphism between schemes smooth over `Spec R`, of relative
dimensions `n + r` and `n`. The pullback of `Ω_{Q/P}` to `X` is a vector bundle of rank `r`. -/
theorem isVectorBundleOfRank_pullback_cokernel_cotangentMap (j : X ⟶ Q) (h : n + r = m) :
    isVectorBundleOfRank X r
      ((Scheme.Modules.pullback j).obj (cokernel (cotangentMap R p))) := by
  subst h
  rw [← FixedRank.cotangentCokernel_obj_obj R p n r]
  exact Scheme.Modules.isVectorBundleOfRank_pullback j
    (FixedRank.cotangentCokernel R p n r).isVectorBundleOfRank_obj_obj

variable (p) in
/-- The pullback of `Ω_{Q/P}` to `X`, for a smooth morphism `p : Q ⟶ P` between schemes smooth over
`Spec R` of relative dimensions `n + r` and `n`, as a finite locally free sheaf of rank `r`. -/
@[expose]
def cotangentCokernelBundle (j : X ⟶ Q) (h : n + r = m) : FixedRank X r :=
  have h := isVectorBundleOfRank_iff.mp
    (isVectorBundleOfRank_pullback_cokernel_cotangentMap R p j h)
  ⟨⟨(Scheme.Modules.pullback j).obj (cokernel (cotangentMap R p)), h.choose⟩, h.choose_spec⟩

/-- The module underlying `cotangentCokernelBundle` is the pullback of `Ω_{Q/P}`. -/
@[simp]
theorem cotangentCokernelBundle_obj_obj (j : X ⟶ Q) (h : n + r = m) :
    (cotangentCokernelBundle R p j h).obj.obj =
      (Scheme.Modules.pullback j).obj (cokernel (cotangentMap R p)) :=
  rfl

include R in
/-- **The rank of the conormal sheaf in a smooth tower.** If `p : Q ⟶ P` is smooth of relative
dimension `r` and `i = j ≫ p`, the conormal sheaf of `j` has rank `c + r` when that of `i` has rank
`c`. -/
theorem isVectorBundleOfRank_conormal_of_comp_eq {i : X ⟶ P} {j : X ⟶ Q} [IsImmersion i]
    [IsImmersion j] {c d : ℕ} (hi : isVectorBundleOfRank X c i.conormalModule)
    (h : j ≫ p = i) (hr : n + r = m) (hd : c + r = d) :
    isVectorBundleOfRank X d j.conormalModule := by
  subst hd
  exact (FixedRank.ofShortExact (E := i.conormalBundle hi)
    (G := cotangentCokernelBundle R p j hr)
    (shortExact_conormalHom R h)).isVectorBundleOfRank_obj_obj

end

end AlgebraicGeometry.Scheme.Hom
