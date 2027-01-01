/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.LocalSite
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Basic

/-!
# Torsors on a local site

On a local site the only covering sieve of the terminal object is the maximal one, so every
covering sieve of the terminal object contains its identity. A torsor under a sheaf of groups is
locally trivial, hence has a global section, so `NonabelianH1 G` is a point for every sheaf of
groups `G` (`CategoryTheory.Sheaf.NonabelianH1.subsingleton_of_isLocalSite`). This is the
nonabelian counterpart of the vanishing of positive-degree abelian cohomology on a local site.
Examples are the small Zariski site of a local ring and the small étale site of a separably closed
field.
-/

public section

open CategoryTheory.Limits

universe w v u

namespace CategoryTheory.Sheaf.NonabelianH1

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- On a local site every torsor under a sheaf of groups is trivial: a covering sieve of the
terminal object contains its identity. -/
instance subsingleton_of_isLocalSite [J.IsLocalSite] (G : Sheaf J GrpCat.{w}) :
    Subsingleton (NonabelianH1 G) :=
  subsingleton_of_isTerminal_of_id_mem terminalIsTerminal fun _ hS ↦
    GrothendieckTopology.IsLocalSite.from_terminal_mem_of_mem J (𝟙 _) hS

end CategoryTheory.Sheaf.NonabelianH1
